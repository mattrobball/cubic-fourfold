module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open scoped Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

universe v₁ u₁ v₂ u₂ v₃ u₃

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

section CoGroth

variable {B : Type u₂} [Category.{v₂} B]
  {F H : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v₃, u₃}}

/-- The functor induced on the contravariant Grothendieck constructions by a strong
transformation sends the fibre inclusion of a morphism to the fibre inclusion of the
image of that morphism under the component of the transformation. -/
@[blueprint "cgMap_iota_map"]
lemma cgMap_ι_map (α : F ⟶ H) {c : B} {x y : F.obj ⟨op c⟩} (u : x ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map α).map
        ((Pseudofunctor.CoGrothendieck.ι F c).map u) =
      (Pseudofunctor.CoGrothendieck.ι H c).map ((α.app ⟨op c⟩).toFunctor.map u) := by
  ext
  · simp
  · change (α.app ⟨op c⟩).toFunctor.map (u ≫ (F.mapId ⟨op c⟩).inv.toNatTrans.app y) ≫
        (α.naturality (𝟙 c).op.toLoc).hom.toNatTrans.app y =
      ((α.app ⟨op c⟩).toFunctor.map u ≫
        (H.mapId ⟨op c⟩).inv.toNatTrans.app ((α.app ⟨op c⟩).toFunctor.obj y)) ≫
        eqToHom _
    simp only [CategoryTheory.op_id, Quiver.Hom.id_toLoc]
    rw [CategoryTheory.Pseudofunctor.StrongTrans.naturality_id_hom_app α ⟨op c⟩ y]
    rw [Functor.map_comp, Category.assoc,
      ← Category.assoc
        ((α.app ⟨op c⟩).toFunctor.map ((F.mapId ⟨op c⟩).inv.toNatTrans.app y))
        ((α.app ⟨op c⟩).toFunctor.map ((F.mapId ⟨op c⟩).hom.toNatTrans.app y))
        ((H.mapId ⟨op c⟩).inv.toNatTrans.app ((α.app ⟨op c⟩).toFunctor.obj y)),
      ← Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app, Functor.map_id,
      Category.id_comp]
    simp

end CoGroth

end HodgeAtoms.Stack
