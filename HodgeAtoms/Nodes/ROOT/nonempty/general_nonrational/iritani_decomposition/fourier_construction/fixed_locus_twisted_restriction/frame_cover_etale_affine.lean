module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.RingTheory.Smooth.Lifting

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace HodgeAtoms.Stack

/-- Étale algebras lift along a surjection of rings, as a pushout square of commutative rings:
if `φ : R ⟶ R₀` is surjective and `ψ : R₀ ⟶ B₀` is étale, there is an étale `α : R ⟶ A` whose
base change along `φ` is `ψ`. -/
theorem exists_etale_isPushout_of_surjective_affine {R R₀ B₀ : CommRingCat.{u}}
    (φ : R ⟶ R₀) (hφ : Function.Surjective φ.hom) (ψ : R₀ ⟶ B₀) (hψ : ψ.hom.Etale) :
    ∃ (A : CommRingCat.{u}) (α : R ⟶ A) (β : A ⟶ B₀),
      α.hom.Etale ∧ IsPushout φ α ψ β := by
  algebraize [φ.hom, ψ.hom]
  obtain ⟨A, _, _, hA, ⟨eq⟩⟩ :=
    Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective R R₀ B₀ hφ
  let e : CommRingCat.of (R₀ ⊗[R] A) ≅ B₀ := eq.toRingEquiv.toCommRingCatIso
  refine ⟨.of A, CommRingCat.ofHom (algebraMap R A),
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := R₀) (B := A)).toRingHom ≫
      e.hom, RingHom.etale_algebraMap.mpr hA, ?_⟩
  refine (CommRingCat.isPushout_tensorProduct R R₀ A).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    e ?_ ?_ ?_ ?_
  · simp; rfl
  · simp
  · ext x
    exact eq.commutes x
  · simp

/-- An étale morphism to a closed subscheme extends, near a given point of its source, to an
étale morphism to an affine ambient scheme, and the source is the inverse image of the subscheme. -/
theorem exists_etale_extension_of_isClosedImmersion_affine {U P V : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] (h : V ⟶ U) [Etale h] (v : V) :
    ∃ (V₀ P' : Scheme.{u}) (a : V₀ ⟶ V) (i' : V₀ ⟶ P') (r : P' ⟶ P),
      IsOpenImmersion a ∧ v ∈ Set.range a ∧ IsClosedImmersion i' ∧ Etale r ∧
        IsPullback i' (a ≫ h) r i ∧ IsAffine P' := by
  obtain ⟨P₀, hP₀, hvP, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := i (h v)) (U := ⊤) trivial
  have hU₀ : IsAffineOpen (i ⁻¹ᵁ P₀) := hP₀.preimage i
  obtain ⟨V₀, hV₀, hvV, hVU⟩ :=
    exists_isAffineOpen_mem_and_subset (x := v) (U := h ⁻¹ᵁ (i ⁻¹ᵁ P₀)) hvP
  have hsurj : Function.Surjective (i.appLE P₀ (i ⁻¹ᵁ P₀) le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact i.app_surjective P₀ hP₀
  obtain ⟨A, α, β, hα, hpush⟩ := exists_etale_isPushout_of_surjective_affine _ hsurj
    (h.appLE (i ⁻¹ᵁ P₀) V₀ hVU) (h.etale_appLE hU₀ hV₀ hVU)
  have hlow : IsPullback (Spec.map (i.appLE P₀ (i ⁻¹ᵁ P₀) le_rfl)) hU₀.fromSpec hP₀.fromSpec i :=
    IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec i hP₀ hU₀ le_rfl).symm
      (by rw [hP₀.opensRange_fromSpec, hU₀.opensRange_fromSpec])
  have hsq := (isPullback_SpecMap_of_isPushout _ _ _ _ hpush).flip.paste_vert hlow
  rw [IsAffineOpen.SpecMap_appLE_fromSpec h hU₀ hV₀ hVU] at hsq
  have hαE : Etale (Spec.map α) := HasRingHomProperty.Spec_iff.mpr hα
  refine ⟨Spec _, Spec A, hV₀.fromSpec, Spec.map β, Spec.map α ≫ hP₀.fromSpec, inferInstance, ?_,
    MorphismProperty.of_isPullback hsq.flip ‹_›, inferInstance, hsq, inferInstance⟩
  rw [hV₀.range_fromSpec]
  exact hvV

end HodgeAtoms.Stack
