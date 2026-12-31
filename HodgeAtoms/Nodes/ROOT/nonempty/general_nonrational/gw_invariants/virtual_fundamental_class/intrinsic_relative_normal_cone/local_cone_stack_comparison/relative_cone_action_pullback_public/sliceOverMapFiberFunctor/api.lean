module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.overMapLocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapFiberFunctor
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapFiberFunctor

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










/-- `sliceOverMapFiberFunctor` is faithful on every test fibre. -/
lemma sliceOverMapFiberFunctor_map_injective {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) (V : C)
    {a b : letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
      (totalProj (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'})).Fiber V}
    {φ ψ : a ⟶ b}
    (h : (sliceOverMapFiberFunctor r F hLoc V).map φ =
      (sliceOverMapFiberFunctor r F hLoc V).map ψ) :
    φ = ψ := by
  let _ : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  let _ : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
  rcases φ with ⟨⟨bφ, fφ⟩, hφ⟩
  rcases ψ with ⟨⟨bψ, fψ⟩, hψ⟩
  apply SliceExtension.hom_ext
  have h1 : (⟨(Over.map r).map bφ, fφ⟩ :
      (coGrothendieckOverMapShrink r F hLoc).obj a.1 ⟶
        (coGrothendieckOverMapShrink r F hLoc).obj b.1) =
      ⟨(Over.map r).map bψ, fψ⟩ :=
    congrArg Subtype.val h
  have hbase : bφ = bψ := by
    apply Over.OverMorphism.ext
    exact congrArg (fun k => k.base.left) h1
  subst hbase
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  have hfib : fφ = fψ := by
    cases h1
    rfl
  simp [hfib]











section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
