module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.direct_image_ring_sheaves

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

namespace CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory.Sheaf
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B]

/-- The underlying sheaf of sets of the direct-image ring sheaf is naturally isomorphic
to direct image of the underlying sheaf of sets. -/
@[expose, blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_direct_image_identification"]
noncomputable def underlyingDirectImageIdentification (f : GeometricMorphism J K) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    (sheafCommRingEquivCommRingObj K).functor ⋙
      CommRingObjCat.forget (Sheaf K (Type w)) ⋙ f.R ≅
    ringedDirectImage f ⋙ (sheafCommRingEquivCommRingObj J).functor ⋙
      CommRingObjCat.forget (Sheaf J (Type w)) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.R := inferInstance
  letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let E₁ := sheafCommRingEquivCommRingObj K
  let E₂ := sheafCommRingEquivCommRingObj J
  let T := (finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Sheaf J (Type w)) f.R)
  let A := E₁.functor
  let U := CommRingObjCat.forget (Sheaf K (Type w))
  let V := CommRingObjCat.forget (Sheaf J (Type w))
  let htransport : U ⋙ f.R ≅ T.1 ⋙ V := eqToIso T.2.symm
  change (E₁.functor ⋙ U ⋙ f.R) ≅
    (E₁.functor ⋙ T.1 ⋙ E₂.inverse ⋙ E₂.functor ⋙ V)
  calc
    (A ⋙ U) ⋙ f.R ≅ A ⋙ (U ⋙ f.R) :=
      Functor.associator A U f.R
    _ ≅ A ⋙ (T.1 ⋙ V) :=
      Functor.isoWhiskerLeft A htransport
    _ ≅ (A ⋙ T.1) ⋙ V :=
      (Functor.associator A T.1 V).symm
    _ ≅ (A ⋙ T.1) ⋙ (𝟭 (CommRingObjCat (Sheaf J (Type w))) ⋙ V) :=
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
