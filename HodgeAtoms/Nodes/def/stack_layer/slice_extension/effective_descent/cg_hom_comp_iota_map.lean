module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

public section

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

lemma cgHom_comp_ι_map {X Y : B} {a : G.obj ⟨op X⟩} {y y' : G.obj ⟨op Y⟩} (f : X ⟶ Y)
    (v : a ⟶ (G.map f.op.toLoc).toFunctor.obj y) (u : y ⟶ y') :
    (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨X, a⟩) (Y := ⟨Y, y⟩) f v) ≫ (ι G Y).map u =
      (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨X, a⟩) (Y := ⟨Y, y'⟩) f (v ≫ (G.map f.op.toLoc).toFunctor.map u)) := by
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · exact Category.comp_id f
  · change v ≫ (G.map f.op.toLoc).toFunctor.map (u ≫ (G.mapId _).inv.toNatTrans.app y') ≫
      (G.mapComp (𝟙 Y).op.toLoc f.op.toLoc).inv.toNatTrans.app y' = _
    simp [G.mapComp_id_left_inv_app, Bicategory.Strict.leftUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom, ← Functor.map_comp_assoc, ← Cat.Hom₂.comp_app]

end CoGroth

end HodgeAtoms.Stack
