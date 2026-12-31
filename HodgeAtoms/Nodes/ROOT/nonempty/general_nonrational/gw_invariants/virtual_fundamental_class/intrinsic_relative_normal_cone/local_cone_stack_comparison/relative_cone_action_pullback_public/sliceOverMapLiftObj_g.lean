module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapLiftObj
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















@[simp]
lemma sliceOverMapLiftObj_g {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) {V : C}
    (h : V ⟶ W)
    (b : letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
      (totalProj (Pseudofunctor.shrinkHoms F :
        LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'})).Fiber V)
    (hb : SliceExtension.g b = h ≫ r) :
    SliceExtension.g (sliceOverMapLiftObj r F hLoc h b hb) = h := rfl






section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
