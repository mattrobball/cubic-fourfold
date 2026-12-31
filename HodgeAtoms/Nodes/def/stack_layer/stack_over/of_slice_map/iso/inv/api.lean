module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import all HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext

/-!
# Inverse components of `sliceExtensionMapIso` on points of `inclFibre`

Companion to `sliceExtensionMapIso_hom_app_inclFibre` in `of_slice_map/iso/api.lean`: the same
computation for the inverse component. It also records the inverse variant of
`coGrothendieckMapIso_hom_app`.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false

universe u u₁ v₁ v w

section CoGrothendieckMapIsoInvApp

variable {C : Type u₁} [Category.{v₁} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}

/-- The inverse components of `coGrothendieckMapIso` are the inverse vertical morphisms given by
the inverse components of the isomorphism of strong transformations. -/
theorem coGrothendieckMapIso_inv_app {a b : F ⟶ G} (i : a ≅ b) (x : F.CoGrothendieck) :
    (coGrothendieckMapIso i).inv.app x =
      (Pseudofunctor.CoGrothendieck.ι G x.base).map
        ((i.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) := by
  rfl

end CoGrothendieckMapIsoInvApp

section SliceExtensionMapIsoInvApp

variable {C : Type*} [CategoryTheory.Category C] {S : C}
variable {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}

/-- On an object `(inclFibre T g).obj q`, the inverse component of `sliceExtensionMapIso e`
agrees with `(inclFibre T g).map (e.inv.app q)` conjugated by `sliceMap_inclFibre_eq`. -/
theorem sliceExtensionMapIso_inv_app_inclFibre {α β : F ⟶ H} (e : α ≅ β)
    (T : C) (g : T ⟶ S) (q : F.obj ⟨op (Over.mk g)⟩) :
    ((sliceExtensionMapIso e).inv.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj q) =
      eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq β T g) q) ≫
        (inclFibre T g).map ((e.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app q) ≫
        eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq α T g) q).symm := by
  apply SliceExtension.hom_ext
  have heq : ∀ {x y : (totalProj H).Fiber T} (h : x = y),
      (eqToHom h).1 = eqToHom (congrArg Subtype.val h) := by
    rintro x _ rfl; rfl
  erw [SliceExtension.comp_val, SliceExtension.comp_val, heq, heq]
  have h1 : congrArg Subtype.val (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq β T g) q) =
      rfl := rfl
  have h2 : congrArg Subtype.val (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq α T g) q).symm =
      rfl := rfl
  rw [h1, h2, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (coGrothendieckMapIso e).inv.app ((inclFibre T g).obj q).1 = _
  rw [coGrothendieckMapIso_inv_app]
  rfl

end SliceExtensionMapIsoInvApp

end HodgeAtoms.Stack
