module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Category.Cat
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



lemma cat_strongTrans_nat_id_ext {C D : Cat.{a, b}}
    {kId : C ⟶ C} {hId : D ⟶ D} {f : C ⟶ D}
    (μ : kId ≫ f ⟶ f ≫ hId) (cK : kId ⟶ 𝟙 C) (cH : hId ⟶ 𝟙 D)
    (h : ∀ x : C,
      μ.toNatTrans.app x ≫ cH.toNatTrans.app (f.toFunctor.obj x) =
        f.toFunctor.map (cK.toNatTrans.app x)) :
    μ ≫ f ◁ cH =
      cK ▷ f ≫ (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv := by
  apply Cat.Hom₂.ext
  ext x
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h x


/-! ### Abstract lifting of strong transformations along a fibrewise faithful transformation -/

section AbstractLift










end AbstractLift

/-! ### Slice-extension base change along `r : W ⟶ T` -/



section SlicePullback




end SlicePullback

/-! ### Base change on the affine-line action domain -/


end HodgeAtoms.Stack
