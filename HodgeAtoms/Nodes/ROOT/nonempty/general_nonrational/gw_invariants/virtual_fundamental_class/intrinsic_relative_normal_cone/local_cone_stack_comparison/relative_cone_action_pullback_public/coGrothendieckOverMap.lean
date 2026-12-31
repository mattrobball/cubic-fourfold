module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Category.Quiv
public import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

universe u v w w' x x'

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

set_option quotPrecheck false in
local notation "Quotient" T:arg => LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}

/-! ### Total-category and slice-extension base change along `r : W ⟶ T` -/




set_option backward.isDefEq.respectTransparency false in
/-- Canonical base-change functor on contravariant Grothendieck constructions induced by
precomposing a pseudofunctor on `Over T` with `(Over.map r).op`. -/
def coGrothendieckOverMap {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : Quotient T) :
    ((OverMap r).comp F).CoGrothendieck ⥤ F.CoGrothendieck where
  obj x := ⟨(Over.map r).obj x.base, x.fiber⟩
  map {x y} f := ⟨(Over.map r).map f.base, f.fiber⟩
  map_id x := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change ((F.mapId ⟨op ((Over.map r).obj x.base)⟩).inv ≫
        F.map₂ ((OverMap r).mapId ⟨op x.base⟩).inv).toNatTrans.app x.fiber =
      (F.mapId ⟨op ((Over.map r).obj x.base)⟩).inv.toNatTrans.app x.fiber ≫ eqToHom _
    have h1 : F.map₂ ((OverMap r).mapId ⟨op x.base⟩).inv =
        𝟙 (F.map (𝟙 ((OverMap r).obj ⟨op x.base⟩))) := by
      have h0 : ((OverMap r).mapId ⟨op x.base⟩).inv = 𝟙 _ := Subsingleton.elim _ _
      rw [h0]
      exact F.map₂_id _
    rw [h1]
    simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app, eqToHom_refl, Category.comp_id]
    erw [Category.comp_id]
  map_comp {x y z} f g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change f.fiber ≫ (F.map ((Over.map r).map f.base).op.toLoc).toFunctor.map g.fiber ≫
        ((F.mapComp ((Over.map r).map g.base).op.toLoc
            ((Over.map r).map f.base).op.toLoc).inv ≫
          F.map₂ ((OverMap r).mapComp g.base.op.toLoc f.base.op.toLoc).inv).toNatTrans.app z.fiber =
      (f.fiber ≫ (F.map ((Over.map r).map f.base).op.toLoc).toFunctor.map g.fiber ≫
        (F.mapComp ((Over.map r).map g.base).op.toLoc
            ((Over.map r).map f.base).op.toLoc).inv.toNatTrans.app z.fiber) ≫ eqToHom _
    have h1 : F.map₂ ((OverMap r).mapComp g.base.op.toLoc f.base.op.toLoc).inv =
        𝟙 (F.map ((OverMap r).map g.base.op.toLoc ≫ (OverMap r).map f.base.op.toLoc)) := by
      have h0 : ((OverMap r).mapComp g.base.op.toLoc f.base.op.toLoc).inv = 𝟙 _ :=
        Subsingleton.elim _ _
      rw [h0]
      exact F.map₂_id _
    rw [h1]
    simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app, eqToHom_refl, Category.comp_id]
    erw [Category.comp_id]

















section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
