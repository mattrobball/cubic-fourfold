module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The transported addition operation is the additive-group operation on the inverse image. -/
@[blueprint "CategoryTheory.Sheaf.moduleInverseImageOperations_add"]
theorem moduleInverseImageOperations_add
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf A)) :
    let _ : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let _ : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let X := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let _ : AddGrpObj X := moduleSheafAdditiveObject A M
    let _ : AddGrpObj (f.L.obj X) := f.L.addGrpObjObj
    (moduleInverseImageOperations f A M).1 = AddMonObj.add (X := f.L.obj X) := by
  rfl

/-- The transported scalar-action operation is the inverse image of scalar multiplication. -/
@[blueprint "CategoryTheory.Sheaf.moduleInverseImageOperations_scalar"]
theorem moduleInverseImageOperations_scalar
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf A)) :
    let _ : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let _ : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let X := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let _ : AddGrpObj X := moduleSheafAdditiveObject A M
    let _ : AddGrpObj (f.L.obj X) := f.L.addGrpObjObj
    let e := (RingedToposMorphism.underlyingInverseImageIdentification f).app A
    (moduleInverseImageOperations f A M).2.2.2 =
      (e.inv ▷ f.L.obj X) ≫ Functor.LaxMonoidal.μ f.L
        ((sheafCompose J (forget CommRingCat.{w})).obj A) X ≫
        f.L.map (moduleSheafScalarAction A M) := by
  rfl

/-- The addition identity for inverse-image operations holds on each section. -/
@[blueprint "CategoryTheory.Sheaf.moduleInverseImageOperations_add_app"]
theorem moduleInverseImageOperations_add_app
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf A)) :
    let _ : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let _ : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let X := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let _ : AddGrpObj X := moduleSheafAdditiveObject A M
    let _ : AddGrpObj (f.L.obj X) := f.L.addGrpObjObj
    ∀ (V : Dᵒᵖ),
      let L := (moduleInverseImage f A).obj M
      letI : AddCommGroup (L.val.obj V) := moduleInverseImageAddCommGroup f A M V
      ∀ (m n : L.val.obj V),
        m + n = (AddMonObj.add (X := f.L.obj X)).hom.app V (m, n) := by
  dsimp
  intro V m n
  rfl

/-- The scalar-action identity for inverse-image operations holds on each section. -/
@[blueprint "CategoryTheory.Sheaf.moduleInverseImageOperations_scalar_app"]
theorem moduleInverseImageOperations_scalar_app
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf A)) :
    let _ : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let _ : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let X := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let _ : AddGrpObj X := moduleSheafAdditiveObject A M
    let _ : AddGrpObj (f.L.obj X) := f.L.addGrpObjObj
    let SR := (sheafCompose J (forget CommRingCat.{w})).obj A
    let e := (RingedToposMorphism.underlyingInverseImageIdentification f).app A
    ∀ (V : Dᵒᵖ),
      let L := (moduleInverseImage f A).obj M
      letI := moduleInverseImageSectionModule f A M V
      ∀ (r : ((ringedInverseImage f).obj A).obj.obj V) (m : L.val.obj V),
        r • m = (Functor.LaxMonoidal.μ f.L SR X ≫
          f.L.map (moduleSheafScalarAction A M)).hom.app V (e.inv.hom.app V r, m) := by
  dsimp
  intro V r m
  rfl

end CategoryTheory.Sheaf
