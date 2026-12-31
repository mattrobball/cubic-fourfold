module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.overMapLocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapFiberFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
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
lemma sliceOverMapFiberFunctor_g {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) (V : C)
    (a : letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
      (totalProj (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'})).Fiber V) :
    SliceExtension.g ((sliceOverMapFiberFunctor r F hLoc V).obj a) = SliceExtension.g a ≫ r := by
  let _ : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  let _ : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
  rcases a with ⟨⟨⟨A₀, _, fA⟩, xA⟩, hA⟩
  change A₀ = V at hA
  subst hA
  rfl












section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
