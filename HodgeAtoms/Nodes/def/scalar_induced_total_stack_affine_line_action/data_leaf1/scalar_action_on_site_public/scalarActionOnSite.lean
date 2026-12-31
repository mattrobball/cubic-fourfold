module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_on_site_public.scalarActionRestriction
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_on_site_public.scalarAction_transport

@[expose] public section

universe v u v' u' w

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max v' w, max u' w}}
  (L : StructureSheafLinearPicardStack J O P)




set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The given scalar functors on the fibres form a pseudonatural action over the site. -/
@[blueprint "scalar_action_on_site"]
noncomputable def scalarActionOnSite :
    Pseudofunctor.StrongTrans (scalarProdPseudofunctor O.obj P) P where
  app c := (scalarActionComponent L c.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (scalarActionRestriction L f.as.unop).symm
  naturality_naturality := by
    intro a b f g η
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp
  naturality_id := by
    intro ⟨c⟩
    apply Cat.Hom₂.ext
    ext x
    obtain ⟨⟨s⟩, x⟩ := x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app]
    change (L.scalarRestriction (𝟙 c.unop) s).inv.app x ≫
        (P.mapId ⟨c⟩).hom.toNatTrans.app ((L.scalar c.unop s).obj x) =
      ((L.scalar c.unop (O.obj.map (𝟙 c) s)).map ((P.mapId ⟨c⟩).hom.toNatTrans.app x) ≫
        eqToHom (congrArg (fun r => (L.scalar c.unop r).obj x)
          (O.obj.map_id_apply c s))) ≫ eqToHom rfl ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id]
    rw [scalarAction_transport L c.unop (O.obj.map_id_apply c s)]
    rw [← cancel_epi ((L.scalarRestriction (𝟙 c.unop) s).hom.app x)]
    simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using (L.restriction_id c.unop s x).symm
  naturality_comp := by
    intro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g
    apply Cat.Hom₂.ext
    ext x
    obtain ⟨⟨s⟩, x⟩ := x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app]
    change (L.scalarRestriction (g.as.unop ≫ f.as.unop) s).inv.app x ≫
        (P.mapComp f g).hom.toNatTrans.app ((L.scalar a.unop s).obj x) =
      ((L.scalar c.unop (O.obj.map (f.as ≫ g.as) s)).map ((P.mapComp f g).hom.toNatTrans.app x) ≫
        eqToHom (congrArg (fun r => (L.scalar c.unop r).obj
          ((P.map g).toFunctor.obj ((P.map f).toFunctor.obj x)))
          (O.obj.map_comp_apply f.as g.as s))) ≫ eqToHom rfl ≫
      (L.scalarRestriction g.as.unop (O.obj.map f.as s)).inv.app ((P.map f).toFunctor.obj x) ≫
      eqToHom rfl ≫ (P.map g).toFunctor.map ((L.scalarRestriction f.as.unop s).inv.app x) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [scalarAction_transport L c.unop (O.obj.map_comp_apply f.as g.as s)]
    rw [← cancel_epi ((L.scalarRestriction (g.as.unop ≫ f.as.unop) s).hom.app x)]
    have h := L.restriction_comp f.as.unop g.as.unop s x
    change _ ≫ eqToHom _ ≫
        (L.scalar c.unop (O.obj.map g.as (O.obj.map f.as s))).map
          ((P.mapComp f g).hom.toNatTrans.app x) =
        (P.mapComp f g).hom.toNatTrans.app ((L.scalar a.unop s).obj x) ≫
          (P.map g).toFunctor.map ((L.scalarRestriction f.as.unop s).hom.app x) ≫
          (L.scalarRestriction g.as.unop (O.obj.map f.as s)).hom.app
            ((P.map f).toFunctor.obj x) at h
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h]
    simp only [Iso.hom_inv_id_app_assoc, Category.assoc]
    rw [← (P.map g).toFunctor.map_comp, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm.trans
      (congrArg (fun k => (P.mapComp f g).hom.toNatTrans.app ((L.scalar a.unop s).obj x) ≫ k)
        ((P.map g).toFunctor.map_id ((P.map f).toFunctor.obj ((L.scalar a.unop s).obj x))).symm)

end HodgeAtoms
