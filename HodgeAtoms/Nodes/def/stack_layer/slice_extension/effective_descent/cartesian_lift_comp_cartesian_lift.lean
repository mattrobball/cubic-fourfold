module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

noncomputable section

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

section CoGroth

variable {B : Type u₂} [Category.{v₂} B] {G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v₃, u₃}}

lemma cartesianLift_comp_cartesianLift {X Y Z : B} {z : G.obj ⟨op Z⟩}
    (f : X ⟶ Y) (φ : Y ⟶ Z) (q : X ⟶ Z) (h : f ≫ φ = q) :
    cartesianLift ((G.map φ.op.toLoc).toFunctor.obj z) f ≫ cartesianLift z φ =
      (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨X, (G.map f.op.toLoc).toFunctor.obj ((G.map φ.op.toLoc).toFunctor.obj z)⟩) (Y := ⟨Z, z⟩) q ((G.mapComp' φ.op.toLoc f.op.toLoc q.op.toLoc (by subst h; rfl)).inv.toNatTrans.app z)) := by
  subst h
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · rfl
  · change 𝟙 _ ≫ (G.map f.op.toLoc).toFunctor.map (𝟙 _) ≫
      (G.mapComp φ.op.toLoc f.op.toLoc).inv.toNatTrans.app z = _
    erw [Pseudofunctor.mapComp'_eq_mapComp]
    simp

end CoGroth

end HodgeAtoms.Stack
