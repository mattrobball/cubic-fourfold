module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

section Helpers

open Opposite Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The canonical morphism `X ×_Z X ⟶ Y ×_Z Y` induced by `p : X ⟶ Y` over `Z`. -/
noncomputable def twoFibreProductSquareMap {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z) :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} (p.vcomp q) (p.vcomp q) ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q q where
  app b :=
    Cat.Hom.ofFunctor
      { obj := fun x => ⟨(p.app b).toFunctor.obj x.fst, (p.app b).toFunctor.obj x.snd, x.iso⟩
        map := fun k => ⟨(p.app b).toFunctor.map k.fst, (p.app b).toFunctor.map k.snd, k.w⟩
        map_id := fun _ => by
          apply CategoricalPullback.hom_ext <;> exact CategoryTheory.Functor.map_id _ _
        map_comp := fun _ _ => by
          apply CategoricalPullback.hom_ext <;> exact CategoryTheory.Functor.map_comp _ _ _ }
  naturality {a b} u :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (p.naturality u)).app x.fst)
        ((Cat.Hom.toNatIso (p.naturality u)).app x.snd)
        (by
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
          dsimp only [CategoryTheory.Functor.comp_obj, TauCeti.Stack.twoFiberProduct]
          erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}, twoFibreProduct_map_obj_iso_hom.{u, u + 1}, hc₁, hc₂_inv]
          simp only [Category.assoc]
          erw [← CategoryTheory.Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app,
            CategoryTheory.Functor.map_id, Category.comp_id]
          rfl))
      (fun k => by
        apply CategoricalPullback.hom_ext
        · exact (Cat.Hom.toNatIso (p.naturality u)).hom.naturality k.fst
        · exact (Cat.Hom.toNatIso (p.naturality u)).hom.naturality k.snd))
  naturality_naturality {a b u v} η := by
    obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext <;> simp
  naturality_id a := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · dsimp [TauCeti.Stack.twoFiberProduct]
      simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      change (p.naturality (𝟙 a)).hom.toNatTrans.app x.fst ≫
          (Y.toSchPseudofunctor.mapId a).hom.toNatTrans.app ((p.app a).toFunctor.obj x.fst) = _
      rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Category.assoc,
        Cat.Hom.inv_hom_id_toNatTrans_app]
      exact Category.comp_id _
    · dsimp [TauCeti.Stack.twoFiberProduct]
      simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      change (p.naturality (𝟙 a)).hom.toNatTrans.app x.snd ≫
          (Y.toSchPseudofunctor.mapId a).hom.toNatTrans.app ((p.app a).toFunctor.obj x.snd) = _
      rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Category.assoc,
        Cat.Hom.inv_hom_id_toNatTrans_app]
      exact Category.comp_id _
  naturality_comp {a b c} u v := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · dsimp [TauCeti.Stack.twoFiberProduct]
      simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapComp'_eq_mapComp]
      change (p.naturality (u ≫ v)).hom.toNatTrans.app x.fst ≫
          (Y.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app ((p.app a).toFunctor.obj x.fst) =
        (p.app c).toFunctor.map ((X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app x.fst) ≫
          (p.naturality v).hom.toNatTrans.app ((X.toSchPseudofunctor.map u).toFunctor.obj x.fst) ≫
          (Y.toSchPseudofunctor.map v).toFunctor.map ((p.naturality u).hom.toNatTrans.app x.fst)
      rw [Pseudofunctor.StrongTrans.naturality_comp_hom_app, Category.assoc, Category.assoc,
        Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
      erw [Category.comp_id]
    · dsimp [TauCeti.Stack.twoFiberProduct]
      simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapComp'_eq_mapComp]
      change (p.naturality (u ≫ v)).hom.toNatTrans.app x.snd ≫
          (Y.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app ((p.app a).toFunctor.obj x.snd) =
        (p.app c).toFunctor.map ((X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app x.snd) ≫
          (p.naturality v).hom.toNatTrans.app ((X.toSchPseudofunctor.map u).toFunctor.obj x.snd) ≫
          (Y.toSchPseudofunctor.map v).toFunctor.map ((p.naturality u).hom.toNatTrans.app x.snd)
      rw [Pseudofunctor.StrongTrans.naturality_comp_hom_app, Category.assoc, Category.assoc,
        Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
      erw [Category.comp_id]

end Helpers

end HodgeAtoms.Stack

end
