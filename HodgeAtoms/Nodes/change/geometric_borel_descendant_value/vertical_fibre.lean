module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z
set_option backward.isDefEq.respectTransparency false

/-- Full faithfulness on total categories restricts to every fibre. -/
theorem fibreFullFaithfulOfTotal {C : Type u} [Category.{v} C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (α : F ⟶ G)
    [(Pseudofunctor.CoGrothendieck.map α).Full]
    [(Pseudofunctor.CoGrothendieck.map α).Faithful] (U : C) :
    (α.app ⟨op U⟩).toFunctor.Full ∧ (α.app ⟨op U⟩).toFunctor.Faithful := by
  let L := (α.app ⟨op U⟩).toFunctor
  let T := Pseudofunctor.CoGrothendieck.map α
  have bij (x y : F.obj ⟨op U⟩) :
      Function.Bijective (fun f : x ⟶ (F.map (𝟙 U).op.toLoc).toFunctor.obj y => L.map f) := by
    let a : F.CoGrothendieck := ⟨U, x⟩
    let b : F.CoGrothendieck := ⟨U, y⟩
    constructor
    · intro f g h
      have e : (⟨𝟙 U, f⟩ : a ⟶ b) = ⟨𝟙 U, g⟩ := by
        apply T.map_injective
        exact congrArg (fun k => (⟨𝟙 U, k ≫
          (α.naturality (𝟙 U).op.toLoc).hom.toNatTrans.app y⟩ : T.obj a ⟶ T.obj b)) h
      injection e
    · intro f
      obtain ⟨⟨r, g⟩, h⟩ := T.map_surjective (X := a) (Y := b)
        ⟨𝟙 U, f ≫ (α.naturality (𝟙 U).op.toLoc).hom.toNatTrans.app y⟩
      have er : r = 𝟙 U := congrArg Pseudofunctor.CoGrothendieck.Hom.base h
      subst r
      refine ⟨g, ?_⟩
      apply (cancel_mono ((α.naturality (𝟙 U).op.toLoc).hom.toNatTrans.app y)).mp
      injection h
  let e := Cat.Hom.toNatIso (F.mapId ⟨op U⟩)
  constructor
  · constructor
    intro x y f
    obtain ⟨g, hg⟩ := (bij x y).2 (f ≫ L.map (e.inv.app y))
    change L.map g = f ≫ L.map (e.inv.app y) at hg
    refine ⟨g ≫ e.hom.app y, ?_⟩
    change L.map _ = _
    rw [L.map_comp, hg, Category.assoc, ← L.map_comp, e.inv_hom_id_app]
    exact (congrArg (f ≫ ·) (L.map_id y)).trans (Category.comp_id f)
  · constructor
    intro x y f g h
    apply (cancel_mono (e.inv.app y)).mp
    apply (bij x y).1
    simp only [Functor.map_comp, L, h]

end HodgeAtoms
