module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Hironaka.Algebra.Smooth.EtaleCriterion

/-! # Multiples of an étale coordinate -/

public section
open Polynomial KaehlerDifferential TensorProduct
namespace HodgeAtoms
universe u

/-- **Étale coordinates and differentials.** For a smooth algebra of finite presentation, an element is an étale
coordinate if and only if its differential is a basis of the differentials. -/
theorem etale_aeval_iff_bijective {A : Type u} {B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FormallySmooth A B] [Algebra.FinitePresentation A B] (x : B) :
    (aeval x : A[X] →ₐ[A] B).toRingHom.Etale ↔ Function.Bijective (fun b : B => b • D A B x) := by
  let : Algebra A[X] B := (aeval x : A[X] →ₐ[A] B).toRingHom.toAlgebra
  have hX : algebraMap A[X] B X = x := aeval_X x
  have : IsScalarTower A A[X] B := .of_algebraMap_eq fun a => ((aeval x : A[X] →ₐ[A] B).commutes a).symm
  let E : B ≃ₗ[B] B ⊗[A[X]] Ω[A[X]⁄A] := (AlgebraTensorModule.rid A[X] B B).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl B B) (polynomialEquiv A).symm
  have hE (b : B) : mapBaseChange A A[X] B (E b) = b • D A B x := by
    have : E b = b ⊗ₜ ((1 : A[X]) • D A A[X] X) := rfl
    rw [this, one_smul, mapBaseChange_tmul, map_D, hX]
  have e : (fun b : B => b • D A B x) = mapBaseChange A A[X] B ∘ E := funext fun b => (hE b).symm
  rw [e, Function.Bijective.of_comp_iff _ E.bijective]
  change Algebra.Etale A[X] B ↔ _
  exact ⟨fun _ => (tensorKaehlerEquivOfFormallyEtale A A[X] B).bijective,
    fun h => Algebra.etale_of_bijective_mapBaseChange A A[X] B h⟩

/-- An algebra with an étale coordinate is smooth of finite presentation. -/
theorem smooth_of_etale_aeval {A : Type u} {B : Type u} [CommRing A] [CommRing B] [Algebra A B] (x : B)
    (h : (aeval x : A[X] →ₐ[A] B).toRingHom.Etale) :
    Algebra.FormallySmooth A B ∧ Algebra.FinitePresentation A B := by
  let : Algebra A[X] B := (aeval x : A[X] →ₐ[A] B).toRingHom.toAlgebra
  have : IsScalarTower A A[X] B := .of_algebraMap_eq fun a => ((aeval x : A[X] →ₐ[A] B).commutes a).symm
  have : Algebra.Etale A[X] B := h
  exact ⟨.comp A A[X] B, .trans A A[X] B⟩

/-- **Generators of the ideal of an étale coordinate.** Let `x` be an étale coordinate and `u` an element that generates
the same ideal. Then there is an element `f`, invertible where `u` vanishes, such that `u` is an étale coordinate
on every étale algebra where `f` is invertible. -/
theorem exists_etale_aeval_of_span_eq {A : Type u} {B : Type u} [CommRing A] [CommRing B] [Algebra A B] (x y : B)
    (hx : (aeval x : A[X] →ₐ[A] B).toRingHom.Etale) (hy : Ideal.span {x} = Ideal.span {y}) :
    ∃ f : B, IsCoprime f y ∧ ∀ (B' : Type u) [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B'), φ.toRingHom.Etale →
      IsUnit (φ f) → (aeval (φ y) : A[X] →ₐ[A] B').toRingHom.Etale := by
  obtain ⟨h₁, h₂⟩ := smooth_of_etale_aeval x hx
  have hb := (etale_aeval_iff_bijective x).mp hx
  obtain ⟨e, he⟩ : ∃ e, e * x = y := Ideal.mem_span_singleton'.mp (hy ▸ Ideal.subset_span rfl)
  obtain ⟨e', he'⟩ : ∃ e', e' * y = x := Ideal.mem_span_singleton'.mp (hy ▸ Ideal.subset_span rfl)
  obtain ⟨f, hf⟩ := hb.2 (D A B y)
  obtain ⟨t, ht⟩ := hb.2 (D A B e')
  simp only at hf ht
  have h : e' * f + y * t = 1 := by
    apply hb.1
    simp only
    have k := (D A B).leibniz e' y
    rw [he', ← hf, ← ht, smul_smul, smul_smul, ← add_smul] at k
    rw [one_smul]
    exact k.symm
  refine ⟨f, ⟨e', t, by rw [← h]; ring⟩, fun B' _ _ φ hφ hu => ?_⟩
  have hx' : (aeval (φ x) : A[X] →ₐ[A] B').toRingHom.Etale := by
    have : (aeval (φ x) : A[X] →ₐ[A] B') = φ.comp (aeval x) := by ext; simp
    rw [this]
    exact RingHom.Etale.stableUnderComposition (aeval x : A[X] →ₐ[A] B).toRingHom φ.toRingHom hx hφ
  obtain ⟨h₁', h₂'⟩ := smooth_of_etale_aeval (φ x) hx'
  have hb' := (etale_aeval_iff_bijective (φ x)).mp hx'
  refine (etale_aeval_iff_bijective (φ y)).mpr ?_
  let : Algebra B B' := φ.toRingHom.toAlgebra
  have : IsScalarTower A B B' := .of_algebraMap_eq fun a => (φ.commutes a).symm
  have k := congrArg (map A A B B') hf
  rw [map_smul, map_D, map_D] at k
  have k' : D A B' (φ y) = φ f • D A B' (φ x) := k.symm.trans (algebraMap_smul B' f (D A B' (φ x))).symm
  obtain ⟨w, hw⟩ := hu
  have : (fun b : B' => b • D A B' (φ y)) = (fun b : B' => b • D A B' (φ x)) ∘ fun b => b * φ f := by
    funext b
    simp only [Function.comp, k', smul_smul]
  rw [this, ← hw]
  exact hb'.comp (Units.mulRight_bijective w)

end HodgeAtoms
