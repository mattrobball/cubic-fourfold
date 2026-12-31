module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_ring_sheaves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data_public.Iso

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

@[expose] section

namespace CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory.Sheaf
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B]

/-- An invertible geometric two-morphism induces the natural isomorphism of ring-sheaf
inverse images by transport of its inverse-image natural isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison"]
noncomputable def inverseImageTwoMorphismComparison
    {f f' : GeometricMorphism J K} (t : GeometricMorphism.Iso f f') :
    ringedInverseImage f ≅ ringedInverseImage f' := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : PreservesFiniteLimits f'.L := f'.preservesFiniteLimits
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  letI : f'.L.Braided := Functor.Braided.ofChosenFiniteProducts f'.L
  let E₁ := sheafCommRingEquivCommRingObj J
  let E₂ := sheafCommRingEquivCommRingObj K
  let comparison :=
    (finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) f.L f'.L t.alpha).1
  change E₁.functor ⋙
      (finiteProductCommRingObjectTransport.1
        (Sheaf J (Type w)) (Sheaf K (Type w)) f.L).1 ⋙ E₂.inverse ≅
    E₁.functor ⋙
      (finiteProductCommRingObjectTransport.1
        (Sheaf J (Type w)) (Sheaf K (Type w)) f'.L).1 ⋙ E₂.inverse
  exact (Functor.associator E₁.functor
      (finiteProductCommRingObjectTransport.1
        (Sheaf J (Type w)) (Sheaf K (Type w)) f.L).1 E₂.inverse) ≪≫
    Functor.isoWhiskerLeft E₁.functor
      (Functor.isoWhiskerRight comparison E₂.inverse) ≪≫
    (Functor.associator E₁.functor
      (finiteProductCommRingObjectTransport.1
        (Sheaf J (Type w)) (Sheaf K (Type w)) f'.L).1 E₂.inverse).symm

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
