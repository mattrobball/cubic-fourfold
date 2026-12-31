module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

section Helpers

open Opposite Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The canonical strong transformation `F ×_G F ⟶ F ×_H F` induced by `q : G ⟶ H` between
pseudofunctors on `Cᵒᵖ`. -/
noncomputable def twoFibreProductDiagMap {C : Type u} [Category.{v} C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (p : F ⟶ G) (q : G ⟶ H) :
    TauCeti.Stack.twoFiberProduct.{w, v} p p ⟶ TauCeti.Stack.twoFiberProduct.{w, v} (p.vcomp q) (p.vcomp q) where
  app b :=
    Cat.Hom.ofFunctor
      { obj := fun x => ⟨x.fst, x.snd, (q.app b).toFunctor.mapIso x.iso⟩
        map := fun k => ⟨k.fst, k.snd, by
          change (q.app b).toFunctor.map ((p.app b).toFunctor.map k.fst) ≫
              (q.app b).toFunctor.map _ =
            (q.app b).toFunctor.map _ ≫
              (q.app b).toFunctor.map ((p.app b).toFunctor.map k.snd)
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, k.w]⟩
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> rfl }
  naturality {a b} u :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        have hc₁ := Pseudofunctor.StrongTrans.comp_naturality_hom_app p q u x.fst
        have hc₂_hom := Pseudofunctor.StrongTrans.comp_naturality_hom_app p q u x.snd
        have hc₂_inv : ((p.vcomp q).naturality u).inv.toNatTrans.app x.snd =
            (q.naturality u).inv.toNatTrans.app ((p.app a).toFunctor.obj x.snd) ≫
              (q.app b).toFunctor.map ((p.naturality u).inv.toNatTrans.app x.snd) := by
          have h1 : ((p.vcomp q).naturality u).hom.toNatTrans.app x.snd ≫
              ((q.naturality u).inv.toNatTrans.app ((p.app a).toFunctor.obj x.snd) ≫
                (q.app b).toFunctor.map ((p.naturality u).inv.toNatTrans.app x.snd)) = 𝟙 _ := by
            erw [hc₂_hom]
            rw [Category.assoc, ← Category.assoc ((q.naturality u).hom.toNatTrans.app _),
              Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp, ← CategoryTheory.Functor.map_comp,
              Cat.Hom.hom_inv_id_toNatTrans_app, CategoryTheory.Functor.map_id]
            rfl
          calc ((p.vcomp q).naturality u).inv.toNatTrans.app x.snd
              = ((p.vcomp q).naturality u).inv.toNatTrans.app x.snd ≫ 𝟙 _ := (Category.comp_id _).symm
            _ = ((p.vcomp q).naturality u).inv.toNatTrans.app x.snd ≫
                  (((p.vcomp q).naturality u).hom.toNatTrans.app x.snd ≫
                    ((q.naturality u).inv.toNatTrans.app ((p.app a).toFunctor.obj x.snd) ≫
                      (q.app b).toFunctor.map ((p.naturality u).inv.toNatTrans.app x.snd))) := by rw [h1]
            _ = _ := by rw [← Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp]
        have hnat := (Cat.Hom.toNatIso (q.naturality u)).hom.naturality x.iso.hom
        dsimp only [Iso.refl_hom, CategoryTheory.Functor.comp_obj, TauCeti.Stack.twoFiberProduct]
        erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
          Category.comp_id, twoFibreProduct_map_obj_iso_hom.{v, w}]
        simp only [CategoryTheory.Functor.mapIso_hom]
        erw [twoFibreProduct_map_obj_iso_hom.{v, w}, hc₁, hc₂_inv]
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        dsimp at hnat ⊢
        erw [← Category.assoc ((q.naturality u).hom.toNatTrans.app _), ← hnat, Category.assoc,
          ← Category.assoc ((q.naturality u).hom.toNatTrans.app _),
          Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
        rfl))
      (fun k => by
        apply CategoricalPullback.hom_ext <;>
          exact (Category.comp_id _).trans (Category.id_comp _).symm))
  naturality_naturality {a b u v} η := by
    obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext <;> simp
  naturality_id a := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      rfl
    · simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      rfl
  naturality_comp {a b c} u v := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapComp'_eq_mapComp]
      erw [Category.comp_id]
      rfl
    · simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapComp'_eq_mapComp]
      erw [Category.comp_id]
      rfl

end Helpers

end HodgeAtoms.Stack

end
