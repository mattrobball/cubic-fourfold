module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapLiftHom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapLiftHom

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












set_option backward.isDefEq.respectTransparency false in
/-- The fibrewise base-change functor recovers `ψ` from the lift that uses the same
underlying base arrow and transports the fibre component of `ψ` along the base equality. -/
@[simp]
theorem sliceOverMapFiberFunctor_map_liftHom {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) (V : C)
    {a b : letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
      (totalProj (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'})).Fiber V}
    (hg : SliceExtension.g a = SliceExtension.g b)
    (ψ : (sliceOverMapFiberFunctor r F hLoc V).obj a ⟶
      (sliceOverMapFiberFunctor r F hLoc V).obj b) :
    (sliceOverMapFiberFunctor r F hLoc V).map (sliceOverMapLiftHom r F hLoc V hg ψ) = ψ := by
  let _ : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  let _ : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
  rcases a with ⟨⟨⟨A₀, rA, fA⟩, xA⟩, hA⟩
  rcases b with ⟨⟨⟨B₀, rB, fB⟩, xB⟩, hB⟩
  change A₀ = V at hA
  change B₀ = V at hB
  subst hA
  subst hB
  rcases ψ with ⟨⟨bψ, fψ⟩, hψ⟩
  apply SliceExtension.hom_ext
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · exact Over.OverMorphism.ext rfl
  · dsimp [sliceOverMapFiberFunctor, fiberMapOfTotal, Functor.Fiber.inducedFunctor,
      Functor.Fiber.fiberInclusion, sliceOverMapLiftHom, coGrothendieckOverMapShrink]









section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
