module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

section Helpers

open Opposite Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The canonical morphism `X ×_Z W ⟶ Y ×_Z W` induced by `p : X ⟶ Y` over `Z`. -/
noncomputable def twoFibreProductCompMap {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    {W : StackInGroupoids.{u}} (t : StackInGroupoids.Hom W Z) :
    StackInGroupoids.Hom (twoFibreProductStack (p.vcomp q) t) (twoFibreProductStack q t) where
  app b :=
    Cat.Hom.ofFunctor
      { obj := fun x => ⟨(p.app b).toFunctor.obj x.fst, x.snd, x.iso⟩
        map := fun k => ⟨(p.app b).toFunctor.map k.fst, k.snd, k.w⟩
        map_id := fun _ => by
          apply CategoricalPullback.hom_ext
          · exact CategoryTheory.Functor.map_id _ _
          · rfl
        map_comp := fun _ _ => by
          apply CategoricalPullback.hom_ext
          · exact CategoryTheory.Functor.map_comp _ _ _
          · rfl }
  naturality {a b} u :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (p.naturality u)).app x.fst) (Iso.refl _) (by
          dsimp only [Iso.refl_hom]
          erw [CategoryTheory.Functor.map_id, Category.comp_id,
            twoFibreProduct_map_obj_iso_hom.{u, u + 1}, twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
          have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app p q u x.fst
          exact (Category.assoc _ _ _).symm.trans
            (congrArg (fun k => k ≫ (Z.toSchPseudofunctor.map u).toFunctor.map x.iso.hom ≫
              (t.naturality u).inv.toNatTrans.app x.snd) hc.symm)))
      (fun {x y} k => by
        apply CategoricalPullback.hom_ext
        · exact (Cat.Hom.toNatIso (p.naturality u)).hom.naturality k.fst
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))
  naturality_naturality {a b u v} η := by
    obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext <;> simp
  naturality_id a := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · dsimp [twoFibreProductStack, StackInGroupoids.twoFiberProduct]
      simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      change (p.naturality (𝟙 a)).hom.toNatTrans.app x.fst ≫
          (Y.toSchPseudofunctor.mapId a).hom.toNatTrans.app ((p.app a).toFunctor.obj x.fst) = _
      rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Category.assoc,
        Cat.Hom.inv_hom_id_toNatTrans_app]
      exact Category.comp_id _
    · dsimp [twoFibreProductStack, StackInGroupoids.twoFiberProduct]
      simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      rfl
  naturality_comp {a b c} u v := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · dsimp [twoFibreProductStack, StackInGroupoids.twoFiberProduct]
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
    · dsimp [twoFibreProductStack, StackInGroupoids.twoFiberProduct]
      simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapComp'_eq_mapComp]
      erw [Category.comp_id]
      rfl

end Helpers

end HodgeAtoms.Stack

end
