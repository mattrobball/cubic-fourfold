module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Group.MinimalAxioms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageMap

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











/-- The inverse-image functor on sheaves of modules over the transported coefficient ring. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image"]
noncomputable def moduleInverseImage (f : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w}) :
    SheafOfModules.{w} (ringCatSheaf A) ⥤
      SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f).obj A)) where
  obj M := moduleInverseImageObject f A M
  map h := moduleInverseImageMap f A h
  map_id M := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    change (f.L.map ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map (𝟙 M))).hom.app V x = x
    rw [(SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map_id, f.L.map_id]
    rfl
  map_comp h k := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    change (f.L.map ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map (h ≫ k))).hom.app V x =
      (f.L.map ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map k)).hom.app V ((f.L.map ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map h)).hom.app V x)
    rw [(SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map_comp, f.L.map_comp]
    rfl

end CategoryTheory.Sheaf
