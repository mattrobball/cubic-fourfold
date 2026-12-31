module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.fiberMapOfTotal
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

universe u v w w' x x'

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor


/-! ### Total-category and slice-extension base change along `r : W ⟶ T` -/





set_option backward.isDefEq.respectTransparency false in
/-- Canonical base-change functor on contravariant Grothendieck constructions of hom-shrunk
pseudofunctors induced by precomposing a pseudofunctor on `Over T` with `(Over.map r).op`. -/
def coGrothendieckOverMapShrink {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) :
    letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
    letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) :=
      fun U => hLoc ⟨op ((Over.map r).obj U.as.unop)⟩
    (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
      LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'}).CoGrothendieck ⥤
      (Pseudofunctor.shrinkHoms F :
        LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}).CoGrothendieck :=
  letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) :=
    fun U => hLoc ⟨op ((Over.map r).obj U.as.unop)⟩
  { obj := fun x => ⟨(Over.map r).obj x.base, x.fiber⟩
    map := fun {x y} f => ⟨(Over.map r).map f.base, f.fiber⟩
    map_id := fun x => by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      apply (ShrinkHoms.inverse (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map_injective
      change (ShrinkHoms.inverse (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map
          ((ShrinkHoms.functor (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map
            (((F.mapId ⟨op ((Over.map r).obj x.base)⟩).inv ≫
              F.map₂ ((OverMap r).mapId ⟨op x.base⟩).inv).toNatTrans.app x.fiber)) =
        (ShrinkHoms.inverse (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map
          ((ShrinkHoms.functor (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map
            ((F.mapId ⟨op ((Over.map r).obj x.base)⟩).inv.toNatTrans.app x.fiber) ≫ eqToHom _)
      have h1 : F.map₂ ((OverMap r).mapId ⟨op x.base⟩).inv =
          𝟙 (F.map (𝟙 ((OverMap r).obj ⟨op x.base⟩))) := by
        have h0 : ((OverMap r).mapId ⟨op x.base⟩).inv = 𝟙 _ := Subsingleton.elim _ _
        rw [h0]
        exact F.map₂_id _
      rw [h1]
      simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app, eqToHom_refl, Category.comp_id,
        shrinkHoms_inverse_map_functor_map]
      erw [Category.comp_id]
    map_comp := fun {x y z} f g => by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      apply (ShrinkHoms.inverse (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map_injective
      change (ShrinkHoms.inverse (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map
          (f.fiber ≫
            (ShrinkHoms.functor (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map
              ((F.map ((Over.map r).map f.base).op.toLoc).toFunctor.map
                ((ShrinkHoms.inverse (F.obj ⟨op ((Over.map r).obj y.base)⟩)).map g.fiber)) ≫
            (ShrinkHoms.functor (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map
              (((F.mapComp ((Over.map r).map g.base).op.toLoc
                  ((Over.map r).map f.base).op.toLoc).inv ≫
                F.map₂ ((OverMap r).mapComp g.base.op.toLoc f.base.op.toLoc).inv).toNatTrans.app
                z.fiber)) =
        (ShrinkHoms.inverse (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map
          ((f.fiber ≫
            (ShrinkHoms.functor (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map
              ((F.map ((Over.map r).map f.base).op.toLoc).toFunctor.map
                ((ShrinkHoms.inverse (F.obj ⟨op ((Over.map r).obj y.base)⟩)).map g.fiber)) ≫
            (ShrinkHoms.functor (F.obj ⟨op ((Over.map r).obj x.base)⟩)).map
              ((F.mapComp ((Over.map r).map g.base).op.toLoc
                  ((Over.map r).map f.base).op.toLoc).inv.toNatTrans.app z.fiber)) ≫ eqToHom _)
      have h1 : F.map₂ ((OverMap r).mapComp g.base.op.toLoc f.base.op.toLoc).inv =
          𝟙 (F.map ((OverMap r).map g.base.op.toLoc ≫ (OverMap r).map f.base.op.toLoc)) := by
        have h0 : ((OverMap r).mapComp g.base.op.toLoc f.base.op.toLoc).inv = 𝟙 _ :=
          Subsingleton.elim _ _
        rw [h0]
        exact F.map₂_id _
      rw [h1]
      simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app, eqToHom_refl, Category.comp_id]
      erw [Category.comp_id] }



/-- Fibrewise base-change functor on strict fibres of the slice extension. -/
abbrev sliceOverMapFiberFunctor {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) (V : C) :
    letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
    letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) :=
      fun U => hLoc ⟨op ((Over.map r).obj U.as.unop)⟩
    (totalProj (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'})).Fiber V ⥤
      (totalProj (Pseudofunctor.shrinkHoms F :
        LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'})).Fiber V :=
  letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) :=
    fun U => hLoc ⟨op ((Over.map r).obj U.as.unop)⟩
  fiberMapOfTotal
    (coGrothendieckOverMapShrink r F hLoc)
    (fun _ => rfl)
    (fun {V} {a b} φ hφ => by
      have aux : ∀ {V' V : C} (h : V' ⟶ V),
          (totalProj (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
            LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'})).IsHomLift h φ →
          (totalProj (Pseudofunctor.shrinkHoms F :
            LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'})).IsHomLift h
            ((coGrothendieckOverMapShrink r F hLoc).map φ) := by
        intro V' V h hφ
        cases hφ
        exact Functor.IsHomLift.map ((coGrothendieckOverMapShrink r F hLoc).map φ)
      exact aux (𝟙 V) hφ) V













section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
