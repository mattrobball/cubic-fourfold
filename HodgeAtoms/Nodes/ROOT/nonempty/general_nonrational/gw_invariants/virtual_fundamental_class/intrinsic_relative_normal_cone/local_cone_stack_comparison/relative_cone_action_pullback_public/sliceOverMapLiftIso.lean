module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.liftIsoOfFaithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapFiberFunctor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapLiftHom.api
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

universe u v w w' x x'

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor


/-! ### Total-category and slice-extension base change along `r : W ⟶ T` -/


















/-- Lift an isomorphism in the target strict fibre between images of objects over the same
`V ⟶ W` back to an isomorphism in the pulled-back strict fibre. -/
def sliceOverMapLiftIso {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) (V : C)
    {a b : letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
      (totalProj (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'})).Fiber V}
    (hg : SliceExtension.g a = SliceExtension.g b)
    (ψ : (sliceOverMapFiberFunctor r F hLoc V).obj a ≅
      (sliceOverMapFiberFunctor r F hLoc V).obj b) :
    a ≅ b :=
  letI : (sliceOverMapFiberFunctor r F hLoc V).Faithful :=
    ⟨fun h => sliceOverMapFiberFunctor_map_injective r F hLoc V h⟩
  liftIsoOfFaithful (sliceOverMapFiberFunctor r F hLoc V)
    (fun x y => SliceExtension.g x = SliceExtension.g y)
    (fun h => h.symm)
    (fun hab φ => ⟨sliceOverMapLiftHom r F hLoc V hab φ,
      sliceOverMapFiberFunctor_map_liftHom r F hLoc V hab φ⟩)
    hg ψ



section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
