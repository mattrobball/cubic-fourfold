module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w w' a b

attribute [local instance] CategoryTheory.uliftCategory

/-! ### Generic bicategorical helpers for strong transformations into `Cat` -/

lemma cat_strongTrans_nat_id_app {C : Type*} [Category* C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b}} (α : F ⟶ G)
    (V : LocallyDiscrete Cᵒᵖ) (x : F.obj V) :
    (α.naturality (𝟙 V)).hom.toNatTrans.app x ≫
        (G.mapId V).hom.toNatTrans.app ((α.app V).toFunctor.obj x) =
      (α.app V).toFunctor.map ((F.mapId V).hom.toNatTrans.app x) := by
  have h := congrArg (fun t => t.toNatTrans.app x) (α.naturality_id V)
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h




/-! ### Abstract lifting of strong transformations along a fibrewise faithful transformation -/

section AbstractLift










end AbstractLift

/-! ### Slice-extension base change along `r : W ⟶ T` -/



section SlicePullback




end SlicePullback

/-! ### Base change on the affine-line action domain -/


end HodgeAtoms.Stack
