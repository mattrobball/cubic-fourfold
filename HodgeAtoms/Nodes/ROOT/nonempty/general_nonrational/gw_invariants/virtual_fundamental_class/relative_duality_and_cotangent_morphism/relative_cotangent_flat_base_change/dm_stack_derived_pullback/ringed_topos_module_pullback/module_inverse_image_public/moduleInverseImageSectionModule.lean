module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Group.MinimalAxioms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageScalarLaws

/-!
# Inverse image of sheaves of modules

The data are the transported sectionwise operations. The coefficient ring is
exactly `ringedInverseImage`, with its existing underlying-set comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}






/-- The section module is rebuilt from the specified transported action and its laws. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.section_module_structure", instance_reducible]
noncomputable def moduleInverseImageSectionModule (f : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf A)) (V : Dᵒᵖ) :
    letI := moduleInverseImageAddCommGroup f A M V
    Module (((ringedInverseImage f).obj A).obj.obj V) ((f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)).obj.obj V) := by
  letI := moduleInverseImageAddCommGroup f A M V
  let h := moduleInverseImageScalarLaws f A M V
  exact {
    smul := fun r m => (moduleInverseImageOperations f A M).2.2.2.hom.app V (r, m)
    one_smul := h.1
    mul_smul := h.2.1
    smul_zero := h.2.2.1
    smul_add := h.2.2.2.1
    add_smul := h.2.2.2.2.1
    zero_smul := h.2.2.2.2.2 }






end CategoryTheory.Sheaf
