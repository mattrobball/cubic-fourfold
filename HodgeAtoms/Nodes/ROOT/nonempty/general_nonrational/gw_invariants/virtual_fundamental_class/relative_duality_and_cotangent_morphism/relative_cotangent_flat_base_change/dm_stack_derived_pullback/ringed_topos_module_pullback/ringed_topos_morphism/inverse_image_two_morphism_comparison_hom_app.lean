module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

section

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

section

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- Component formula for `inverseImageTwoMorphismComparison` on a ring sheaf `A`. -/
theorem inverseImageTwoMorphismComparison_hom_app
    {f f' : GeometricMorphism J K} (t : GeometricMorphism.Iso f f')
    (A : Sheaf J CommRingCat.{w}) :
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let : PreservesFiniteLimits f'.L := f'.preservesFiniteLimits
    let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let : f'.L.Braided := Functor.Braided.ofChosenFiniteProducts f'.L
    let E₁ : Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) :=
      sheafCommRingEquivCommRingObj J
    let E₂ : Sheaf K CommRingCat.{w} ≌ CommRingObjCat (Sheaf K (Type w)) :=
      sheafCommRingEquivCommRingObj K
    (inverseImageTwoMorphismComparison t).hom.app A =
      E₂.inverse.map
        ((finiteProductCommRingObjectTransport.2.2.2.1
          (Sheaf J (Type w)) (Sheaf K (Type w)) f.L f'.L t.alpha).1.hom.app
          (E₁.functor.obj A)) := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : PreservesFiniteLimits f'.L := f'.preservesFiniteLimits
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let : f'.L.Braided := Functor.Braided.ofChosenFiniteProducts f'.L
  let E₁ : Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) :=
    sheafCommRingEquivCommRingObj J
  let E₂ : Sheaf K CommRingCat.{w} ≌ CommRingObjCat (Sheaf K (Type w)) :=
    sheafCommRingEquivCommRingObj K
  let N := (finiteProductCommRingObjectTransport.2.2.2.1
    (Sheaf J (Type w)) (Sheaf K (Type w)) f.L f'.L t.alpha).1
  change 𝟙 _ ≫ E₂.inverse.map (N.hom.app (E₁.functor.obj A)) ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.id_comp]

end

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
