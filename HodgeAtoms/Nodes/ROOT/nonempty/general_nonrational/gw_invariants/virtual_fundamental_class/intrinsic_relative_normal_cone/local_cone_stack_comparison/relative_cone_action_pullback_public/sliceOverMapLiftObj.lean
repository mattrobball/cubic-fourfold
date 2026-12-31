module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.shrinkOverMap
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














/-- Lift `b` to the strict fibre of the total projection of `shrinkOverMap r F hLoc`,
with structure map `h` and fibre component transported along `hb`. -/
def sliceOverMapLiftObj {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) {V : C}
    (h : V ⟶ W)
    (b : letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
      (totalProj (Pseudofunctor.shrinkHoms F :
        LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'})).Fiber V)
    (hb : SliceExtension.g b = h ≫ r) :
    (totalProj (shrinkOverMap r F hLoc)).Fiber V :=
  letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  let x : (Pseudofunctor.shrinkHoms F :
      LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}).obj ⟨op (Over.mk (h ≫ r))⟩ :=
    hb ▸ ((SliceExtension.base_eq b).symm ▸ b.1.fiber)
  SliceExtension.mk (F := shrinkOverMap r F hLoc) h x







section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
