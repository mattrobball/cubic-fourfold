module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_ring_sheaves

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

@[expose] section

namespace CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory.Sheaf
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The underlying sheaf of sets of the inverse-image ring sheaf is naturally isomorphic
to inverse image of the underlying sheaf of sets. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification"]
noncomputable def underlyingInverseImageIdentification (f : GeometricMorphism J K) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    (sheafCommRingEquivCommRingObj J).functor ⋙
      CommRingObjCat.forget (Sheaf J (Type w)) ⋙ f.L ≅
    ringedInverseImage f ⋙ (sheafCommRingEquivCommRingObj K).functor ⋙
      CommRingObjCat.forget (Sheaf K (Type w)) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let E₁ := sheafCommRingEquivCommRingObj J
  let E₂ := sheafCommRingEquivCommRingObj K
  let T := (finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Sheaf K (Type w)) f.L)
  let A := E₁.functor
  let U := CommRingObjCat.forget (Sheaf J (Type w))
  let V := CommRingObjCat.forget (Sheaf K (Type w))
  let htransport : U ⋙ f.L ≅ T.1 ⋙ V := eqToIso T.2.symm
  change (E₁.functor ⋙ CommRingObjCat.forget (Sheaf J (Type w)) ⋙ f.L) ≅
    (E₁.functor ⋙ T.1 ⋙ E₂.inverse ⋙ E₂.functor ⋙
      CommRingObjCat.forget (Sheaf K (Type w)))
  calc
    (A ⋙ U) ⋙ f.L ≅ A ⋙ (U ⋙ f.L) :=
      Functor.associator A U f.L
    _ ≅ A ⋙ (T.1 ⋙ V) :=
      Functor.isoWhiskerLeft A htransport
    _ ≅ (A ⋙ T.1) ⋙ V :=
      (Functor.associator A T.1 V).symm
    _ ≅ (A ⋙ T.1) ⋙ (𝟭 (CommRingObjCat (Sheaf K (Type w))) ⋙ V) :=
      Functor.isoWhiskerLeft (A ⋙ T.1) (Functor.leftUnitor V).symm
    _ ≅ (A ⋙ T.1) ⋙ ((E₂.inverse ⋙ E₂.functor) ⋙ V) :=
      Functor.isoWhiskerLeft (A ⋙ T.1)
        (Functor.isoWhiskerRight E₂.counitIso.symm V)
    _ ≅ ((A ⋙ T.1) ⋙ (E₂.inverse ⋙ E₂.functor)) ⋙ V :=
      (Functor.associator (A ⋙ T.1) (E₂.inverse ⋙ E₂.functor) V).symm
    _ ≅ (((A ⋙ T.1) ⋙ E₂.inverse) ⋙ E₂.functor) ⋙ V :=
      Functor.isoWhiskerRight
        (Functor.associator (A ⋙ T.1) E₂.inverse E₂.functor).symm V

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
