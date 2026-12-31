module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Etale.Normal

/-!
# Étale base change of a normal modification

Let `A` be étale over `R` and let `N` be a normal domain over `R` whose elements lie in `R` after
multiplication by a power of `s`. A domain `E` over `A` and `N` that is integral over the products
of elements of `A` and `N`, and whose elements lie in `A` after multiplication by a power of `s`, is
the tensor product of `A` and `N` over `R`.
-/

public section

open TensorProduct

universe u

namespace HodgeAtoms

/-- An element of a domain `E` which is integral over an integrally closed subring `C` and becomes
an element of `C` after multiplication by a nonzero element of `C` lies in `C`. -/
private theorem exists_algebraMap_eq_of_isIntegral {C E : Type*} [CommRing C] [CommRing E]
    [IsDomain C] [IsDomain E] [IsIntegrallyClosed C] [Algebra C E]
    (hinj : Function.Injective (algebraMap C E)) {e : E} (he : IsIntegral C e) {c d : C}
    (hd : d ≠ 0) (h : algebraMap C E d * e = algebraMap C E c) : ∃ c', algebraMap C E c' = e := by
  let F := FractionRing C
  let L := FractionRing E
  have hinjL : Function.Injective (algebraMap C L) := by
    rw [IsScalarTower.algebraMap_eq C E L]
    exact (IsFractionRing.injective E L).comp hinj
  let g : F →ₐ[C] L := IsFractionRing.liftAlgHom (g := Algebra.ofId C L) hinjL
  have hdF : algebraMap C F d ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective C F)]
  have hdL : algebraMap C L d ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ hinjL]
  have hg : g (algebraMap C F c / algebraMap C F d) = algebraMap E L e := by
    rw [map_div₀, AlgHom.commutes, AlgHom.commutes, div_eq_iff hdL, mul_comm,
      IsScalarTower.algebraMap_apply C E L, IsScalarTower.algebraMap_apply C E L, ← map_mul, h]
  have h1 : IsIntegral C (algebraMap C F c / algebraMap C F d) := by
    rw [← isIntegral_algHom_iff g g.toRingHom.injective, hg]
    exact he.algebraMap
  obtain ⟨c', hc'⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  refine ⟨c', IsFractionRing.injective E L ?_⟩
  rw [← hg, ← hc', AlgHom.commutes, IsScalarTower.algebraMap_apply C E L]

/-- If every element of `N` lies in `R` after multiplication by a power of `s`, then every element
of `A ⊗[R] N` lies in `A` after multiplication by a power of `s`. -/
private theorem exists_pow_mul_eq_tmul_one {R A N : Type*} [CommRing R] [CommRing A] [CommRing N]
    [Algebra R A] [Algebra R N] (s : R)
    (hN : ∀ x : N, ∃ (k : ℕ) (r : R), algebraMap R N s ^ k * x = algebraMap R N r)
    (t : A ⊗[R] N) : ∃ (k : ℕ) (a : A), s ^ k • t = a ⊗ₜ[R] (1 : N) := by
  induction t with
  | tmul a x =>
    obtain ⟨k, r, h⟩ := hN x
    refine ⟨k, r • a, ?_⟩
    rw [← TensorProduct.tmul_smul, Algebra.smul_def, map_pow, h, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨k₁, a₁, h₁⟩ := h₁
    obtain ⟨k₂, a₂, h₂⟩ := h₂
    refine ⟨k₁ + k₂, s ^ k₂ • a₁ + s ^ k₁ • a₂, ?_⟩
    rw [smul_add, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
      ← h₁, ← h₂, smul_smul, smul_smul, pow_add, mul_comm (s ^ k₂) (s ^ k₁)]

variable {R A N E : Type u} [CommRing R] [CommRing A] [CommRing N] [CommRing E]
  [Algebra R A] [Algebra R N] [Algebra R E] [Algebra A E] [Algebra N E]
  [IsScalarTower R A E] [IsScalarTower R N E] [IsDomain N] [IsDomain E]
  (s : R) (hN : ∀ x : N, ∃ (k : ℕ) (r : R), algebraMap R N s ^ k * x = algebraMap R N r)
  (hsE : algebraMap R E s ≠ 0) (hAE : Function.Injective (algebraMap A E))

omit [IsDomain E] in
include hN hsE hAE in
/-- For `A` flat over `R`, the products of elements of `A` and `N` in `E` satisfy only the relations
of the tensor product. -/
theorem productMap_injective_of_modification [Module.Flat R A] :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R A E)
      (IsScalarTower.toAlgHom R N E)) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨k, a, h⟩ := exists_pow_mul_eq_tmul_one s hN t
  have h1 := congrArg (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R A E)
    (IsScalarTower.toAlgHom R N E)) h
  rw [map_smul, ht, smul_zero, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one] at h1
  have h2 : a = 0 := hAE (by rw [map_zero]; exact h1.symm)
  rw [h2, TensorProduct.zero_tmul] at h
  have hsN : algebraMap R N s ≠ 0 := by
    intro h0
    apply hsE
    rw [IsScalarTower.algebraMap_apply R N E, h0, map_zero]
  have hinj : Function.Injective (LinearMap.lsmul R N (s ^ k)) := by
    intro x y hxy
    simp only [LinearMap.lsmul_apply, Algebra.smul_def, map_pow] at hxy
    exact mul_left_cancel₀ (pow_ne_zero k hsN) hxy
  have h3 := Module.Flat.lTensor_preserves_injective_linearMap (M := A) _ hinj
  apply h3
  rw [map_zero]
  refine Eq.trans ?_ h
  clear ht h h1 h3
  induction t with
  | tmul a x =>
    rw [LinearMap.lTensor_tmul, LinearMap.lsmul_apply, TensorProduct.tmul_smul]
  | add t₁ t₂ h₁ h₂ => rw [map_add, smul_add, h₁, h₂]

include hN hsE hAE in
/-- Let `A` be étale over `R`, let `N` be an integrally closed domain over `R` and `E` a domain over
`A` and `N`. Suppose that the elements of `N` lie in `R`, and those of `E` in `A`, after
multiplication by a power of `s`, and that `E` is integral over a ring `T` whose image in `E`
consists of sums of products of elements of `A` and `N`. Then `E` is the tensor product of `A` and
`N` over `R`. -/
theorem productMap_bijective_of_modification [Algebra.Etale R A] [IsIntegrallyClosed N]
    (hE : ∀ e : E, ∃ (k : ℕ) (a : A), algebraMap R E s ^ k * e = algebraMap A E a)
    {T : Type*} [CommRing T] (κ : T →+* E) (hκ : κ.IsIntegral)
    (hκr : ∀ t, κ t ∈ (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R A E)
      (IsScalarTower.toAlgHom R N E)).range) :
    Function.Bijective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R A E)
      (IsScalarTower.toAlgHom R N E)) := by
  have hflat : Module.Flat R A := inferInstance
  have hinj := productMap_injective_of_modification s hN hsE hAE
  refine ⟨hinj, fun e => ?_⟩
  let φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R A E)
    (IsScalarTower.toAlgHom R N E)
  have hdom : IsDomain (A ⊗[R] N) := hinj.isDomain φ.toRingHom
  have hclosed : IsIntegrallyClosed (A ⊗[R] N) := by
    have h1 : IsDomain (N ⊗[R] A) :=
      (Algebra.TensorProduct.comm R N A).injective.isDomain
        (Algebra.TensorProduct.comm R N A).toRingEquiv.toRingHom
    have h2 : IsIntegrallyClosed (N ⊗[R] A) :=
      TauCeti.Algebra.Etale.isIntegrallyClosed N (N ⊗[R] A)
    exact IsIntegrallyClosed.of_equiv (Algebra.TensorProduct.comm R N A).toRingEquiv
  let algCE : Algebra (A ⊗[R] N) E := φ.toRingHom.toAlgebra
  -- `E` is integral over the image of the tensor product
  have hint : φ.toRingHom.IsIntegral := by
    let ε : A ⊗[R] N ≃+* φ.toRingHom.range := RingEquiv.ofBijective φ.toRingHom.rangeRestrict
      ⟨fun x y h => hinj (congrArg Subtype.val h), φ.toRingHom.rangeRestrict_surjective⟩
    let κ' : T →+* A ⊗[R] N := ε.symm.toRingHom.comp (κ.codRestrict φ.toRingHom.range hκr)
    have h1 : φ.toRingHom.comp κ' = κ := by
      ext t
      have h2 : ε (κ' t) = κ.codRestrict φ.toRingHom.range hκr t := ε.apply_symm_apply _
      exact congrArg Subtype.val h2
    exact RingHom.IsIntegral.tower_top κ' φ.toRingHom (by rw [h1]; exact hκ)
  obtain ⟨k, a, h⟩ := hE e
  have hs : ∀ r : R, φ (r • 1) = algebraMap R E r := fun r => by
    rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one]
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_isIntegral (C := A ⊗[R] N) (E := E) hinj (hint e)
    (c := a ⊗ₜ[R] 1) (d := s ^ k • 1) (by
      intro h0
      have h1 := hs (s ^ k)
      rw [h0, map_zero, map_pow] at h1
      exact pow_ne_zero k hsE h1.symm)
    (by
      change φ (s ^ k • 1) * e = φ (a ⊗ₜ[R] 1)
      rw [hs, map_pow, h]
      simp [φ, Algebra.TensorProduct.productMap_apply_tmul])
  exact ⟨c, hc⟩

end HodgeAtoms
