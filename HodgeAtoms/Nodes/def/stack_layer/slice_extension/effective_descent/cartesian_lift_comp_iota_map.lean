module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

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

/-! ### More morphisms of the Grothendieck construction -/

section CoGroth

variable {B : Type u₂} [Category.{v₂} B] {G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v₃, u₃}}

lemma cartesianLift_comp_ι_map {X Y : B} {y y' : G.obj ⟨op Y⟩} (f : X ⟶ Y) (u : y ⟶ y') :
    cartesianLift y f ≫ (ι G Y).map u =
      (ι G X).map ((G.map f.op.toLoc).toFunctor.map u) ≫ cartesianLift y' f := by
  rw [ι_map_comp_cartesianLift]
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · exact Category.comp_id f
  · change 𝟙 _ ≫ (G.map f.op.toLoc).toFunctor.map (u ≫ (G.mapId _).inv.toNatTrans.app y') ≫
      (G.mapComp (𝟙 Y).op.toLoc f.op.toLoc).inv.toNatTrans.app y' = _
    simp [G.mapComp_id_left_inv_app, Bicategory.Strict.leftUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom, ← Functor.map_comp_assoc, ← Cat.Hom₂.comp_app]

end CoGroth

end HodgeAtoms.Stack
