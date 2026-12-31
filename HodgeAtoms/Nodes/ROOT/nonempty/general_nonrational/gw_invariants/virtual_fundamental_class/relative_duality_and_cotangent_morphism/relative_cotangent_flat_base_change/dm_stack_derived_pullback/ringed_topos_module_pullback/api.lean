module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageObject
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageScalarLaws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageSectionModule
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageObject
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageScalarLaws
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageSectionModule

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Addition on module direct-image sections is the section operation of the
transported internal additive group. -/
@[blueprint "module_direct_image_add_app"]
theorem moduleDirectImage_add_app
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) (M : SheafOfModules.{w} (ringCatSheaf S))
    (U : Cᵒᵖ) (hP : Limits.PreservesFiniteProducts φ.geometric.R) :
    let X := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let hX := moduleSheafAdditiveObject S M
    let hF := @Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _ φ.geometric.R hP
    let hY : AddGrpObj (φ.geometric.R.obj X) :=
      @CategoryTheory.Functor.addGrpObjObj _ _ _ _ _ _ φ.geometric.R hF X hX
    ∀ x y : ((moduleDirectImage φ).obj M).val.obj U,
      (x + y : ((moduleDirectImage φ).obj M).val.obj U) =
        hY.toAddMonObj.add.hom.app U (x, y) := by
  intro X hX hF hY x y
  rfl

/-- The addition of the internal additive group of a module sheaf, on sections, is
the addition of sections. -/
@[blueprint "CategoryTheory.Sheaf.moduleSheafAdditiveObject_add_hom_app_pair"]
theorem moduleSheafAdditiveObject_add_hom_app_pair
    (A : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf A))
    (V : Cᵒᵖ) (x y : M.val.obj V) :
    ((moduleSheafAdditiveObject A M).toAddMonObj.add).hom.app V (x, y) = x + y := by
  rfl

end CategoryTheory.Sheaf
