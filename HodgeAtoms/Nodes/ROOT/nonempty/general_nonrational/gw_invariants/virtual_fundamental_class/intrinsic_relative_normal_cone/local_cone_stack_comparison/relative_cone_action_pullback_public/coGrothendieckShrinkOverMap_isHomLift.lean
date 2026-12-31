module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.shrinkOverMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapFiberFunctor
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





















section GenericSliceMap

variable {C : Type u} [Category.{v} C] {W T : C}
variable {G : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'}}
variable {H : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}}











end GenericSliceMap

lemma coGrothendieckShrinkOverMap_isHomLift {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) {V : C}
    {a b : (shrinkOverMap r F hLoc).CoGrothendieck} (φ : a ⟶ b)
    (hφ : (totalProj (shrinkOverMap r F hLoc)).IsHomLift (𝟙 V) φ) :
    letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
    let M : (shrinkOverMap r F hLoc).CoGrothendieck ⥤
        (Pseudofunctor.shrinkHoms F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}).CoGrothendieck :=
      coGrothendieckOverMapShrink r F hLoc
    (totalProj (Pseudofunctor.shrinkHoms F :
      LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'})).IsHomLift (𝟙 V)
      (M.map φ) :=
  coGrothendieckOverMapShrink_isHomLift r F hLoc (𝟙 V) φ hφ




end HodgeAtoms.Stack
