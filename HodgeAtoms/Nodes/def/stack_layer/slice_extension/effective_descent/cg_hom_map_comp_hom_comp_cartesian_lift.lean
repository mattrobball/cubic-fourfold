module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_cartesian_lift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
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

section CoGroth

variable {B : Type u₂} [Category.{v₂} B] {G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v₃, u₃}}

lemma cgHom_mapComp'_hom_comp_cartesianLift {X Y Z : B} {a : G.obj ⟨op X⟩} {z : G.obj ⟨op Z⟩}
    (f : X ⟶ Y) (φ : Y ⟶ Z) (q : X ⟶ Z) (h : f ≫ φ = q)
    (v : a ⟶ (G.map q.op.toLoc).toFunctor.obj z) :
    (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨X, a⟩) (Y := ⟨Y, (G.map φ.op.toLoc).toFunctor.obj z⟩) f (v ≫ (G.mapComp' φ.op.toLoc f.op.toLoc q.op.toLoc (by subst h; rfl)).hom.toNatTrans.app z)) ≫
      cartesianLift z φ = (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨X, a⟩) (Y := ⟨Z, z⟩) q v) := by
  have h1 := ι_map_comp_cartesianLift (G := G) f
    (v ≫ (G.mapComp' φ.op.toLoc f.op.toLoc q.op.toLoc (by subst h; rfl)).hom.toNatTrans.app z)
  have h2 := cartesianLift_comp_cartesianLift (G := G) (z := z) f φ q h
  have h3 := ι_map_comp_cgHom (G := G) (y := z) q
    ((G.mapComp' φ.op.toLoc f.op.toLoc q.op.toLoc (by subst h; rfl)).hom.toNatTrans.app z)
    ((G.mapComp' φ.op.toLoc f.op.toLoc q.op.toLoc (by subst h; rfl)).inv.toNatTrans.app z)
  rw [Cat.Hom.hom_inv_id_toNatTrans_app] at h3
  have h4 := ι_map_comp_cartesianLift (G := G) q v
  rw [← h1, Functor.map_comp]
  refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun t => (ι G X).map v ≫ (ι G X).map
    ((G.mapComp' φ.op.toLoc f.op.toLoc q.op.toLoc (by subst h; rfl)).hom.toNatTrans.app z) ≫ t)
    h2).trans ?_
  exact (congrArg (fun t => (ι G X).map v ≫ t) h3).trans h4

end CoGroth

end HodgeAtoms.Stack
