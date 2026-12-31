module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Analytification.Scheme

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A scheme locally of finite type over `Spec ℂ`, regarded as an object of Oka's category of
schemes locally of finite type over `Spec (ULift ℂ)`: the structure morphism is followed by the
isomorphism `Spec ℂ ≅ Spec (ULift ℂ)` induced by the ring isomorphism `ULift ℂ ≃+* ℂ`. -/
@[blueprint "scheme_lft_of_over_complex"]
noncomputable def schemeLFTOfOverComplex (X : Over (Spec (CommRingCat.of ℂ)))
    (hX : LocallyOfFiniteType X.hom) : ComplexAnalytic.SchemeLFTℂ.{0} :=
  ⟨Over.mk (X.hom ≫ Spec.map (CommRingCat.ofHom
      (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom)), by
    have : IsIso (Spec.map (CommRingCat.ofHom
        (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom)) := by
      have : IsIso (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) :=
        (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toCommRingCatIso.isIso_hom
      infer_instance
    change LocallyOfFiniteType (X.hom ≫ _)
    infer_instance⟩

end HodgeAtoms
