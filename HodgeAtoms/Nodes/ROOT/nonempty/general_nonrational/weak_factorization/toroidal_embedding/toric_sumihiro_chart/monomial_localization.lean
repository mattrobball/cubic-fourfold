module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.Basic

/-!
# A local ring described by its monomials is a localization of a monoid algebra
-/

public section

namespace HodgeAtoms

/-- The inclusion of the algebra of a submonoid in a monoid algebra. -/
noncomputable def submonoidAlgebraMap {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) :
    MonoidAlgebra ℂ (Multiplicative S) →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative M) :=
  MonoidAlgebra.mapDomainAlgHom ℂ ℂ S.subtype.toMultiplicative

/-- The inclusion of the algebra of a submonoid maps monomials to monomials. -/
theorem submonoidAlgebraMap_single {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M)
    (m : Multiplicative S) (c : ℂ) :
    submonoidAlgebraMap S (MonoidAlgebra.single m c) =
      MonoidAlgebra.single (Multiplicative.ofAdd (m.toAdd : M)) c :=
  MonoidAlgebra.mapDomain_single

/-- The inclusion of the algebra of a submonoid is injective. -/
theorem submonoidAlgebraMap_injective {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) :
    Function.Injective (submonoidAlgebraMap S) :=
  MonoidAlgebra.mapDomain_injective fun _ _ h => Subtype.ext h

/-- The coefficients of an element of the algebra of a submonoid in the monoid algebra. -/
theorem coeff_submonoidAlgebraMap {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M)
    (a : MonoidAlgebra ℂ (Multiplicative S)) (m : Multiplicative S) :
    (submonoidAlgebraMap S a).coeff (Multiplicative.ofAdd (m.toAdd : M)) = a.coeff m :=
  Finsupp.mapDomain_apply_of_injective
    (f := fun k : Multiplicative S => Multiplicative.ofAdd (k.toAdd : M))
    (fun _ _ h => Subtype.ext h) a.coeff m

/-- An element of a monoid algebra supported in a submonoid lies in the algebra of the submonoid. -/
theorem mem_range_submonoidAlgebraMap {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M)
    (a : MonoidAlgebra ℂ (Multiplicative M)) (ha : ∀ m, a.coeff m ≠ 0 → m.toAdd ∈ S) :
    ∃ b, submonoidAlgebraMap S b = a := by
  refine ⟨∑ m : a.coeff.support, MonoidAlgebra.single
    (Multiplicative.ofAdd (⟨m.1.toAdd, ha _ (Finsupp.mem_support_iff.1 m.2)⟩ : S))
      (a.coeff m.1), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun m _ => submonoidAlgebraMap_single S _ _

/-- Let `O` be a local ring in a field `K` which contains the ring of a commutative semigroup `S` of
characters, such that every element of `O` is a quotient of two combinations of the characters in
`O`, the denominator being a unit of `O`. If `S` consists of the characters in `O`, then `O` is the
localization of the ring of `S` at a prime ideal. A character in this prime ideal is not
invertible in `S`. -/
theorem exists_isLocalization_atPrime_of_monomials {O K M : Type*} [CommRing O] [IsLocalRing O]
    [Field K] [Algebra O K] (hO : Function.Injective (algebraMap O K)) [AddCommGroup M]
    (ι : MonoidAlgebra ℂ (Multiplicative M) →+* K) (hι : Function.Injective ι)
    (hc : ∀ c : ℂ, ι (algebraMap ℂ _ c) ∈ (algebraMap O K).range) (S : AddSubmonoid M)
    (hS : ∀ m : M, m ∈ S ↔ ι (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) ∈
      (algebraMap O K).range)
    (hz : ∀ z ∈ (algebraMap O K).range, ∃ a h : MonoidAlgebra ℂ (Multiplicative M),
      (∀ m, a.coeff m ≠ 0 → ι (MonoidAlgebra.single m 1) ∈ (algebraMap O K).range) ∧
      (∀ m, h.coeff m ≠ 0 → ι (MonoidAlgebra.single m 1) ∈ (algebraMap O K).range) ∧
      h ≠ 0 ∧ (ι h)⁻¹ ∈ (algebraMap O K).range ∧ z = ι a * (ι h)⁻¹) :
    ∃ (l : MonoidAlgebra ℂ (Multiplicative S) →+* O) (p : Ideal (MonoidAlgebra ℂ (Multiplicative S)))
      (_ : p.IsPrime),
      (∀ a, algebraMap O K (l a) = ι (submonoidAlgebraMap S a)) ∧
      (letI := l.toAlgebra; IsLocalization.AtPrime O p) ∧
      ∀ m : S, MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) ∈ p ↔ -m.1 ∉ S := by
  have hmem : ∀ a, ι (submonoidAlgebraMap S a) ∈ (algebraMap O K).range := by
    intro a
    rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum, map_sum, map_sum]
    refine sum_mem fun m _ => ?_
    have h1 : submonoidAlgebraMap S (MonoidAlgebra.single m (a.coeff m)) =
        algebraMap ℂ _ (a.coeff m) *
          MonoidAlgebra.single (Multiplicative.ofAdd (m.toAdd : M)) (1 : ℂ) := by
      rw [submonoidAlgebraMap_single, ← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul,
        mul_one]
    rw [h1, map_mul]
    exact mul_mem (hc _) ((hS _).1 m.toAdd.2)
  choose l₀ hl₀ using hmem
  let l : MonoidAlgebra ℂ (Multiplicative S) →+* O :=
    { toFun := l₀
      map_one' := hO (by rw [hl₀, map_one, map_one, map_one])
      map_mul' := fun a b => hO (by rw [hl₀, map_mul, map_mul, map_mul, hl₀, hl₀])
      map_zero' := hO (by rw [hl₀, map_zero, map_zero, map_zero])
      map_add' := fun a b => hO (by rw [hl₀, map_add, map_add, map_add, hl₀, hl₀]) }
  have hl : ∀ a, algebraMap O K (l a) = ι (submonoidAlgebraMap S a) := hl₀
  let p := (IsLocalRing.maximalIdeal O).comap l
  have hp : p.IsPrime := Ideal.comap_isPrime l _
  have hlinj : Function.Injective l := fun a b h =>
    submonoidAlgebraMap_injective S (hι (by rw [← hl, ← hl, h]))
  have hmp : ∀ a, a ∈ p ↔ ¬ IsUnit (l a) := fun a => by
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hsupp : ∀ a : MonoidAlgebra ℂ (Multiplicative M),
      (∀ m, a.coeff m ≠ 0 → ι (MonoidAlgebra.single m 1) ∈ (algebraMap O K).range) →
        ∃ b, submonoidAlgebraMap S b = a := fun a ha =>
    mem_range_submonoidAlgebraMap S a fun m hm => (hS _).2 (ha m hm)
  refine ⟨l, p, hp, hl, ?_, fun m => ?_⟩
  · let alg := l.toAlgebra
    refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩
    · by_contra hcon
      exact y.2 ((hmp y).2 hcon)
    · obtain ⟨a, h, ha, hh, hh0, hinv, hzah⟩ := hz _ ⟨z, rfl⟩
      obtain ⟨a', rfl⟩ := hsupp a ha
      obtain ⟨h', rfl⟩ := hsupp h hh
      have hh1 : ι (submonoidAlgebraMap S h') ≠ 0 := (map_ne_zero_iff ι hι).2 hh0
      obtain ⟨v, hv⟩ := hinv
      have hu : IsUnit (l h') := by
        refine IsUnit.of_mul_eq_one v (hO ?_)
        rw [map_mul, hl, hv, mul_inv_cancel₀ hh1, map_one]
      refine ⟨⟨a', ⟨h', fun h1 => (hmp h').1 h1 hu⟩⟩, hO ?_⟩
      show algebraMap O K (z * l h') = algebraMap O K (l a')
      rw [map_mul, hl, hl, hzah, inv_mul_cancel_right₀ hh1]
    · rw [hlinj h]
  · rw [hmp, not_iff_not]
    have h1 : ι (MonoidAlgebra.single (Multiplicative.ofAdd m.1) 1) *
        ι (MonoidAlgebra.single (Multiplicative.ofAdd (-m.1)) 1) = 1 := by
      rw [← map_mul, MonoidAlgebra.single_mul_single, ← ofAdd_add, add_neg_cancel, one_mul]
      exact map_one ι
    have h2 : algebraMap O K (l (MonoidAlgebra.single (Multiplicative.ofAdd m) 1)) =
        ι (MonoidAlgebra.single (Multiplicative.ofAdd m.1) 1) := by
      rw [hl, submonoidAlgebraMap_single]
      rfl
    constructor
    · intro h
      obtain ⟨v, hv⟩ := h.exists_right_inv
      refine (hS _).2 ⟨v, ?_⟩
      refine (eq_inv_of_mul_eq_one_right ?_).trans (eq_inv_of_mul_eq_one_right h1).symm
      rw [← h2, ← map_mul, hv, map_one]
    · intro h
      obtain ⟨v, hv⟩ := (hS _).1 h
      refine IsUnit.of_mul_eq_one v (hO ?_)
      rw [map_mul, h2, hv, h1, map_one]

end HodgeAtoms
