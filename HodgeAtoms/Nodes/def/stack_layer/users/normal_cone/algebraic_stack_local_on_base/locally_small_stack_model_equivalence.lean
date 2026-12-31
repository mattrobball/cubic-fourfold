module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Tactic.DepRewrite
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The universe lift of the shrunk pseudofunctor is equivalent to the original pseudofunctor. -/
@[blueprint "locally_small_stack_model_equivalence"]
theorem locallySmallStackModel_equivalence
    (E : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
    [∀ b, LocallySmall.{u} (E.obj b)] :
    ∃ e : Bicategory.Equivalence ((Pseudofunctor.shrinkHoms.{u} E).comp catULift.{u + 1}) E,
      True := by
  let F := (Pseudofunctor.shrinkHoms.{u} E).comp catULift.{u + 1}
  -- Fibrewise, ULiftHom.down after ShrinkHoms.inverse undoes both universe adjustments.
  let app (b) : F.obj b ⟶ E.obj b :=
    Cat.Hom.ofFunctor
      ((ULiftHom.down :
          ULiftHom.{u + 1} (ShrinkHoms (E.obj b)) ⥤ ShrinkHoms (E.obj b)) ⋙
        ShrinkHoms.inverse (E.obj b))
  let nat {a b} (f : a ⟶ b) : F.map f ≫ app b ≅ app a ≫ E.map f :=
    Cat.Hom.isoMk <|
      (Functor.isoWhiskerLeft ((app a).toFunctor ⋙ (E.map f).toFunctor)
          (ShrinkHoms.equivalence (E.obj b)).unitIso).symm ≪≫
        Functor.rightUnitor ((app a).toFunctor ⋙ (E.map f).toFunctor)
  let η : F ⟶ E := {
    app := app
    naturality := nat
    naturality_naturality :=
      Pseudofunctor.naturality_naturality_of_locallyDiscrete F E app nat
    naturality_id := by
      intro a
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app]
      dsimp only [nat]
      rw [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, Iso.trans_hom,
        NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerLeft_inv,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
      have hunit (Y : ↑(E.obj a)) :
          ((ShrinkHoms.equivalence ↑(E.obj a)).unitIso.inv.app Y) = 𝟙 Y := rfl
      erw [hunit, Category.id_comp, Category.id_comp, Pseudofunctor.comp_mapId]
      simp only [Iso.trans_hom, Cat.Hom₂.comp_app, Functor.map_comp, eqToHom_refl,
        Category.comp_id]
      have hcat (Z : ↑(F.obj a)) :
          (catULift.mapId ((Pseudofunctor.shrinkHoms E).obj a)).hom.toNatTrans.app Z = 𝟙 Z :=
        rfl
      erw [hcat]
      simp only [app, Functor.comp_map]
      let down : ULiftHom.{u + 1} (ShrinkHoms ↑(E.obj a)) ⥤ ShrinkHoms ↑(E.obj a) :=
        ULiftHom.down
      have hdown : down.map (𝟙 X) = 𝟙 (down.obj X) := CategoryTheory.Functor.map_id _ _
      erw [hdown]
      have hinv : (ShrinkHoms.inverse ↑(E.obj a)).map (𝟙 (down.obj X)) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      erw [hinv]
      conv_rhs => erw [Category.comp_id]
      have hmap2 :
          (catULift.map₂Iso ((Pseudofunctor.shrinkHoms E).mapId a)).hom.toNatTrans.app X =
            ULiftHom.up.map
              (((Pseudofunctor.shrinkHoms E).mapId a).hom.toNatTrans.app (down.obj X)) :=
        rfl
      erw [hmap2]
      have hdu :
          down.map
              (ULiftHom.up.map
                (((Pseudofunctor.shrinkHoms E).mapId a).hom.toNatTrans.app (down.obj X))) =
            ((Pseudofunctor.shrinkHoms E).mapId a).hom.toNatTrans.app (down.obj X) :=
        rfl
      erw [hdu]
      have hsh :
          ((Pseudofunctor.shrinkHoms E).mapId a).hom.toNatTrans.app (down.obj X) =
            (ShrinkHoms.functor ↑(E.obj a)).map
              ((E.mapId a).hom.toNatTrans.app (down.obj X)) :=
        rfl
      erw [hsh, shrinkHoms_inverse_map_functor_map]
      rfl
    naturality_comp := by
      intro a b c f g
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app]
      dsimp only [nat]
      rw [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, Iso.trans_hom,
        NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerLeft_inv,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
      rw [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, Iso.trans_hom,
        NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerLeft_inv,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
      rw [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, Iso.trans_hom,
        NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerLeft_inv,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
      have hunitC (Y : ↑(E.obj c)) :
          ((ShrinkHoms.equivalence ↑(E.obj c)).unitIso.inv.app Y) = 𝟙 Y := rfl
      have hunitB (Y : ↑(E.obj b)) :
          ((ShrinkHoms.equivalence ↑(E.obj b)).unitIso.inv.app Y) = 𝟙 Y := rfl
      have hmap {C D : Cat} (G : C ⟶ D) (Y : C) :
          G.toFunctor.map (𝟙 Y) = 𝟙 (G.toFunctor.obj Y) :=
        CategoryTheory.Functor.map_id _ _
      erw [hunitC, hunitC, hunitB]
      erw [Pseudofunctor.comp_mapComp]
      rw [Iso.trans_hom, Cat.Hom₂.comp_app]
      simp only [eqToHom_refl]
      conv_lhs => erw [Category.id_comp, Category.id_comp]
      conv_rhs =>
        rhs
        repeat rw! (config := { transparency := .default }) [Category.id_comp]
        rw! (config := { transparency := .default }) [hmap (E.map g)]
        repeat rw! (config := { transparency := .default }) [Category.comp_id]
      erw [Category.comp_id]
      have hmapcomp {C D : Cat} (G : C ⟶ D) {Y Z W : C} (p : Y ⟶ Z) (q : Z ⟶ W) :
          G.toFunctor.map (p ≫ q) = G.toFunctor.map p ≫ G.toFunctor.map q :=
        CategoryTheory.Functor.map_comp _ _ _
      rw! (config := { transparency := .default }) [hmapcomp (app c)]
      rw [PrelaxFunctor.map₂Iso_hom]
      let downA : ULiftHom.{u + 1} (ShrinkHoms ↑(E.obj a)) ⥤ ShrinkHoms ↑(E.obj a) :=
        ULiftHom.down
      let upC : ShrinkHoms ↑(E.obj c) ⥤ ULiftHom.{u + 1} (ShrinkHoms ↑(E.obj c)) :=
        ULiftHom.up
      let downC : ULiftHom.{u + 1} (ShrinkHoms ↑(E.obj c)) ⥤ ShrinkHoms ↑(E.obj c) :=
        ULiftHom.down
      have hmap2 (Z : ↑(F.obj a)) :
          (catULift.map₂ ((Pseudofunctor.shrinkHoms E).mapComp f g).hom).toNatTrans.app Z =
            upC.map
              (((Pseudofunctor.shrinkHoms E).mapComp f g).hom.toNatTrans.app (downA.obj Z)) := rfl
      erw [hmap2]
      simp only [app, Functor.comp_map]
      have hdu :
          downC.map
              (upC.map
                (((Pseudofunctor.shrinkHoms E).mapComp f g).hom.toNatTrans.app (downA.obj X))) =
            ((Pseudofunctor.shrinkHoms E).mapComp f g).hom.toNatTrans.app (downA.obj X) := rfl
      erw [hdu]
      have hsh :
          ((Pseudofunctor.shrinkHoms E).mapComp f g).hom.toNatTrans.app (downA.obj X) =
            (ShrinkHoms.functor ↑(E.obj c)).map
              ((E.mapComp f g).hom.toNatTrans.app (downA.obj X)) := rfl
      erw [hsh, shrinkHoms_inverse_map_functor_map]
      have htail :
          (ShrinkHoms.inverse ↑(E.obj c)).map
              (downC.map
                ((catULift.mapComp ((Pseudofunctor.shrinkHoms E).map f)
                      ((Pseudofunctor.shrinkHoms E).map g)).hom.toNatTrans.app X)) =
            𝟙 ((E.map f ≫ E.map g).toFunctor.obj (downA.obj X)) := by
        simp (config := { instances := true }) [catULift, StrictPseudofunctor.mk'',
          downC, ULiftHom.down, ULiftHom.up, ULiftHom.objDown, ULiftHom.objUp, Cat.of, Cat.str,
          ShrinkHoms.inverse]
        rfl
      erw [htail, Category.comp_id]
      rfl
  }
  have hEq : ∀ b, (η.app b).toFunctor.IsEquivalence := by
    intro b
    let down : ULiftHom.{u + 1} (ShrinkHoms (E.obj b)) ⥤ ShrinkHoms (E.obj b) :=
      ULiftHom.down
    have : down.IsEquivalence :=
      (ULiftHom.equiv (C := ShrinkHoms (E.obj b))).isEquivalence_inverse
    have : (ShrinkHoms.inverse (E.obj b)).IsEquivalence := inferInstance
    exact Functor.isEquivalence_trans down (ShrinkHoms.inverse (E.obj b))
  have e : Bicategory.Equivalence F E := by
    haveI : ∀ a, (η.app a).toFunctor.IsEquivalence := hEq
    exact η.equivalenceOfIsEquivalence
  exact ⟨e, trivial⟩

end HodgeAtoms.Stack
