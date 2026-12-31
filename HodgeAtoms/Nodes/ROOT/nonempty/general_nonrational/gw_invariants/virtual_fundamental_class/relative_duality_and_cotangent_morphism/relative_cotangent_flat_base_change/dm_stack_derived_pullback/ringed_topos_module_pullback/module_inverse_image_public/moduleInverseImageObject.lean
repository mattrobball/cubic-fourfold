module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Group.MinimalAxioms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageSectionModule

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








/-- The inverse image of a module sheaf, rebuilt using Mathlib's presheaf constructor. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.object"]
noncomputable def moduleInverseImageObject (f : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf A)) :
    SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f).obj A)) := by
  let B := (ringedInverseImage f).obj A
  let P := moduleInverseImageAbelianPresheaf f A M
  letI (V : Dᵒᵖ) : Module ((ringCatSheaf B).obj.obj V) (P.obj V) :=
    moduleInverseImageSectionModule f A M V
  exact {
    val := PresheafOfModules.ofPresheaf P (fun {V W} g r m => by
      exact ConcreteCategory.congr_hom (CC := fun X => X)
        ((moduleInverseImageOperations f A M).2.2.2.hom.naturality g).symm (r, m))
    isSheaf := Presheaf.isSheaf_of_isSheaf_comp K P (forget AddCommGrpCat.{w})
      (f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)).property }




end CategoryTheory.Sheaf
