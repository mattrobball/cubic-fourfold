module
public import Mathlib.AlgebraicGeometry.AffineScheme

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Both coordinate maps can be extended with the same identification of the field. -/
theorem regularSpecialization_fieldCoordinates {F L : Type} [Field F] [Field L]
    {X : Scheme.{0}} [IsAffine X] (e : X ≅ Spec (.of L))
    (f : X ⟶ Spec (.of F)) {A B : Type} [CommRing A] [CommRing B]
    (a : Spec (.of F) ⟶ Spec (.of A)) (b : Spec (.of F) ⟶ Spec (.of B)) :
    ∃ (ν : Γ(X, ⊤) ≃+* L) (r : Spec (.of L) ⟶ Spec (.of F))
      (ρ : A →+* L) (σ : B →+* L),
      (X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ν.symm.toRingHom)) ≫ r = f ∧
      Spec.map (CommRingCat.ofHom ρ) = r ≫ a ∧ Spec.map (CommRingCat.ofHom σ) = r ≫ b := by
  let i := Scheme.Γ.mapIso e.symm.op ≪≫ Scheme.ΓSpecIso (.of L)
  let ν : Γ(X, ⊤) ≃+* L := RingEquiv.ofBijective i.hom.hom (ConcreteCategory.bijective_of_isIso i.hom)
  let h := X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ν.symm.toRingHom)
  have : IsIso (CommRingCat.ofHom ν.symm.toRingHom) := by
    exact (ConcreteCategory.isIso_iff_bijective _).mpr ν.symm.bijective
  have : IsIso h := by unfold h; infer_instance
  let r := inv h ≫ f
  obtain ⟨ρ,hρ⟩ := Spec.map_surjective (r ≫ a)
  obtain ⟨σ,hσ⟩ := Spec.map_surjective (r ≫ b)
  exact ⟨ν,r,ρ.hom,σ.hom,IsIso.hom_inv_id_assoc h f,hρ,hσ⟩
end HodgeAtoms.Stack
