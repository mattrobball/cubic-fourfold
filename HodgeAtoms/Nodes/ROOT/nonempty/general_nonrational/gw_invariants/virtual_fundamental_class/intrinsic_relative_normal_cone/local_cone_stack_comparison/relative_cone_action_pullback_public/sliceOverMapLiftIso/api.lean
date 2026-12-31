module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapLiftIso
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapLiftIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.liftIsoOfFaithful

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



















@[simp]
lemma sliceOverMapLiftIso_hom {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) (V : C)
    {a b : letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
      (totalProj (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'})).Fiber V}
    (hg : SliceExtension.g a = SliceExtension.g b)
    (ψ : (sliceOverMapFiberFunctor r F hLoc V).obj a ≅
      (sliceOverMapFiberFunctor r F hLoc V).obj b) :
    (sliceOverMapLiftIso r F hLoc V hg ψ).hom = sliceOverMapLiftHom r F hLoc V hg ψ.hom := by
  apply sliceOverMapFiberFunctor_map_injective r F hLoc V
  rw [sliceOverMapFiberFunctor_map_liftHom]
  dsimp only [sliceOverMapLiftIso, liftIsoOfFaithful]
  exact Exists.choose_spec
    (p := fun φ => (sliceOverMapFiberFunctor r F hLoc V).map φ = ψ.hom) _


section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
